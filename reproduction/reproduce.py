#!/usr/bin/env python3
"""Offline HPGen reconstruction and verification. Python >= 3.9, standard library."""
from __future__ import annotations
import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import zipfile

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent / 'lean'
UP = HERE / 'upstream'
PIN = '9924a353b78b2920c20fdf585ae0e302d6206451'
STRICT = ['-DautoImplicit=false', '-DwarningAsError=true']


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def digest(path):
    return sha(path.read_bytes())


def load(path):
    return json.loads(path.read_text(encoding='utf-8-sig'))


def blob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()


def filename(name, suffix='.lean'):
    require(re.fullmatch(r'[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*', name), 'Bad module name')
    return name.replace('.', '/') + suffix


def write(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(path.name + '.tmp')
    tmp.write_bytes(data)
    tmp.replace(path)


def patches(raw):
    """Read the pinned unified patch. Preserve mixed line endings exactly."""
    lines = raw.splitlines(keepends=True)
    i, edits = 0, {}
    while i < len(lines):
        require(lines[i].startswith(b'--- a/'), 'Bad patch header')
        name = lines[i][6:].rstrip(b'\n').decode()
        require(lines[i+1] == b'+++ b/' + name.encode() + b'\n', 'Patch path mismatch')
        require(name not in edits, 'Duplicate patch')
        edits[name] = []
        i += 2
        while i < len(lines) and lines[i].startswith(b'@@ '):
            match = re.fullmatch(rb'@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@\n', lines[i])
            require(match, 'Invalid hunk')
            a, na, b, nb = (int(x or 1) for x in match.groups())
            i += 1
            old, new = [], []
            while len(old) < na or len(new) < nb:
                line = lines[i]
                require(line[:1] in (b' ', b'-', b'+'), 'Invalid hunk line')
                if line[:1] != b'+':
                    old.append(line[1:])
                if line[:1] != b'-':
                    new.append(line[1:])
                i += 1
            require((len(old), len(new)) == (na, nb), 'Hunk count mismatch')
            edits[name].append((a - int(na > 0), b - int(nb > 0), old, new))
    return edits


def apply(data, hunks, name):
    lines = data.splitlines(keepends=True)
    out, start = [], 0
    for a, b, old, new in hunks:
        require(start <= a and lines[a:a+len(old)] == old, 'Context mismatch: ' + name)
        out.extend(lines[start:a])
        require(len(out) == b, 'Offset mismatch: ' + name)
        out.extend(new)
        start = a + len(old)
    return b''.join(out + lines[start:])


def sources(args):
    files = load(HERE / 'records/objects.json')
    closure = load(UP / 'closure.json')
    port = load(UP / 'gln-4.36.json')
    require(closure['commit'] == port['base_commit'] == PIN, 'Wrong gln commit')
    diff = (UP / 'gln-4.36.patch').read_bytes()
    require(sha(diff) == port['patch_sha256'], 'Patch digest mismatch')
    edits = patches(diff)
    changes = port['changes']
    require(len(edits) == 72 and changes.keys() == edits.keys(), 'Invalid port inventory')
    order = closure['order']
    require(len(set(order)) == len(order) == 586 and len(files) == 647, 'Invalid source inventory')
    src, deps = {}, {}
    with zipfile.ZipFile(UP / 'gln-586.zip') as data:
        require(len(data.namelist()) == 587 and data.read('LICENSE') == (UP / 'LICENSE').read_bytes(),
                'Archive inventory or license changed')
        for n in order:
            rel = filename(n)
            raw = (args.gln / rel).read_bytes() if args.gln else data.read(rel)
            require(blob(raw) == closure['blobs'][n], 'Original git blob mismatch: ' + n)
            if rel in edits:
                require(sha(raw) == changes[rel]['original'], 'Base hash mismatch: ' + n)
                raw = apply(raw, edits[rel], rel)
                require(sha(raw) == changes[rel]['effective'], 'Port hash mismatch: ' + n)
            src[n] = raw
    for n in sorted(set(files) - set(src)):
        require(n.startswith(('Gln', 'HPGen')), 'Unexpected project source')
        src[n] = (LEAN / filename(n)).read_bytes()
    for n, raw in src.items():
        require(sha(raw) == files[n]['sha256'], 'Effective SHA-256 mismatch: ' + n)
        imports = re.findall(r'^[ \t]*import[ \t]+([\w.]+)', raw.decode('utf-8-sig'), re.MULTILINE)
        require(all(x in src or x == 'Mathlib' or x.startswith('Mathlib.') for x in imports),
                'Unpinned import in ' + n)
        deps[n] = set(imports) & src.keys()
        if n in closure['imports']:
            require(set(imports) == set(closure['imports'][n]), 'Upstream imports changed: ' + n)
    reachable, pending = set(), ['GlnAssembly']
    while pending:
        n = pending.pop()
        if n not in reachable:
            reachable.add(n)
            pending.extend(deps[n] - reachable)
    require(reachable == set(src), 'Import closure mismatch')
    remaining = dict(deps)
    while remaining:
        leaves = [n for n in remaining if not (remaining[n] & remaining.keys())]
        require(leaves, 'Import cycle')
        for n in leaves:
            del remaining[n]
    print('Verified 586 upstream Git blobs, 72 ports, 61 local sources and all 647 source digests.')
    if args.lib:
        for n in src:
            require(digest(args.lib / filename(n, '.olean')) == files[n]['object_sha256'],
                    'Snapshot object mismatch: ' + n)
        print('Verified all 647 reference object digests.')
    return src, deps


def stage(work, src):
    marker = work / '.hpgen-reproduction'
    require(not work.exists() or not any(work.iterdir()) or
            (marker.is_file() and marker.read_text() == PIN), 'Use a new or empty --work directory')
    write(marker, PIN.encode())
    for n, body in src.items():
        path = work / 'src' / filename(n)
        if not path.is_file() or digest(path) != sha(body):
            write(path, body)
    print('Staged verified sources under', work / 'src')


def lean_base(args):
    require(args.packages and args.lean, '--lean and --packages are required for this action')
    lock = load(HERE / 'base-lock.json')
    exe = args.lean.resolve(strict=True)
    env = dict(os.environ)
    env.pop('LEAN_SYSROOT', None)
    env.pop('LEAN_PATH', None)
    env['PATH'] = str(exe.parent) + os.pathsep + env.get('PATH', '')
    ver = subprocess.check_output([str(exe), '--version'], env=env, text=True).strip()
    require('version ' + lock['lean'] + ',' in ver and lock['commit'] in ver, 'Wrong Lean build: ' + ver)
    print(ver, flush=True)
    libs = []
    for name, info in sorted(lock['packages'].items()):
        project = args.packages / name
        require((project / '.git').exists(), 'Need pinned Git checkout at ' + str(project))
        rev = subprocess.check_output(['git', '-C', str(project), 'rev-parse', 'HEAD'], text=True).strip()
        require(rev == info['rev'], 'Wrong revision for ' + name)
        lib = project / '.lake' / 'build' / 'lib' / 'lean'
        if name != 'Cli' or lib.is_dir():
            require(lib.is_dir(), 'Missing base library for ' + name)
            libs.append(lib.resolve())
    require((args.packages / 'mathlib/.lake/build/lib/lean/Mathlib.olean').is_file(),
            'Missing prebuilt Mathlib.olean')
    print('Verified Lean version and all nine package Git revisions.', flush=True)
    return exe, libs, env


class Builder:
    def __init__(self, args):
        self.work = args.work
        self.lib = args.lib.resolve() if args.lib else self.work / 'lib'
        self.aux = self.work / 'audit'
        self.logs = self.work / 'logs'
        self.logs.mkdir(exist_ok=True)
        self.aux.mkdir(exist_ok=True)
        self.exe, self.base, self.env = lean_base(args)
        self.threads = '-j' + str(args.threads)
        self.jobs = args.jobs

    def run(self, label, opts, audit=False):
        libs = [self.lib] + ([self.aux] if audit else []) + self.base
        env = dict(self.env, LEAN_PATH=os.pathsep.join(map(str, libs)))
        log = self.logs / (label + '.log')
        with log.open('wb') as out:
            ret = subprocess.run([str(self.exe), self.threads, *map(str, opts)], cwd=self.work, env=env,
                                 stdout=out, stderr=subprocess.STDOUT)
        if ret.returncode or audit:
            text = log.read_bytes().decode('utf-8', errors='replace')
            print(text[-3500:] if ret.returncode else text, flush=True)
        require(ret.returncode == 0, f'{label} failed. See {log}')

    def compile(self, n, folder, auxiliary=False):
        out = (self.aux if auxiliary else self.lib) / filename(n, '.olean')
        flags = ['-DmaxHeartbeats=600000'] if n.startswith('GaussianModel.') else STRICT
        out.parent.mkdir(parents=True, exist_ok=True)
        tmp = out.with_suffix('.staging.olean')
        self.run(n, [*flags, '-R', folder, '-o', tmp, folder / filename(n)], audit=auxiliary)
        tmp.replace(out)
        return out

    def build(self, deps):
        pending = dict(deps)
        in_progress, done = {}, {}
        lock = digest(HERE / 'base-lock.json')
        def build_one(n):
            file = self.work / 'src' / filename(n)
            obj = self.lib / filename(n, '.olean')
            meta = self.logs / (n + '.json')
            key = [lock, digest(file), {k:done[k] for k in sorted(deps[n])}]
            if meta.is_file() and obj.is_file():
                prev = load(meta)
                if prev['key'] == key and prev['object'] == digest(obj):
                    return prev['object']
            h = digest(self.compile(n, self.work / 'src'))
            write(meta, json.dumps({'key':key,'object':h}, sort_keys=True).encode())
            return h
        with concurrent.futures.ThreadPoolExecutor(max_workers=self.jobs) as pool:
            while pending or in_progress:
                ready = [n for n, parents in pending.items() if parents <= done.keys()]
                for n in ready[:self.jobs - len(in_progress)]:
                    in_progress[pool.submit(build_one, n)] = n
                    del pending[n]
                require(in_progress, 'No buildable modules')
                completed, _ = concurrent.futures.wait(in_progress, return_when=concurrent.futures.FIRST_COMPLETED)
                for task in completed:
                    n = in_progress.pop(task)
                    done[n] = task.result()
                    print(f'[{len(done)}/{len(deps)}] {n}', flush=True)
        write(self.work / 'built.json', json.dumps(done, sort_keys=True, indent=2).encode())

    def verify_build(self, src):
        built = load(self.work / 'built.json')
        require(built.keys() == src.keys(), 'Incomplete local build')
        for n in src:
            require(digest(self.lib / filename(n, '.olean')) == built[n], 'Local object mismatch: ' + n)

    def check(self, extended):
        for name in (['Arithmetic', 'Probe', 'Release'] +
                     (['Early', 'PortChecks', 'Resolvent'] if extended else [])):
            self.compile(name, LEAN / 'independent', auxiliary=True)
        self.run('Check', [*STRICT, '-R', HERE, HERE / 'Check.lean'], audit=True)
        if extended:
            for name in ['Trace', 'TraceArithmetic']:
                self.run(name, [*STRICT, '--run', LEAN / 'independent' / filename(name)], audit=True)

    def replay(self):
        self.compile('AuxContracts', HERE, auxiliary=True)
        self.run('ReplayReviewed', [*STRICT, '--run', HERE / 'ReplayReviewed.lean',
                                   'GlnAssembly', 'HPGen.Gln.assembled'], audit=True)
        result = (self.logs / 'ReplayReviewed.log').read_text(encoding='utf-8')
        for phrase in ('Kernel replay accepted HPGen.Gln.assembled', '647 modules',
                       'Uses upstream WeilBound proposition: true'):
            require(phrase in result, 'Missing replay result: ' + phrase)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('action', choices=['verify','prepare','base','build','check','audit','replay','all'])
    p.add_argument('--work', type=Path, default=Path('.hpgen-work'))
    p.add_argument('--gln', type=Path, help='Optional upstream checkout at the pinned commit')
    p.add_argument('--packages', type=Path, help='Pinned prebuilt .lake/packages directory')
    p.add_argument('--lean', type=Path, help='Path to native Lean 4.36.0 executable')
    p.add_argument('--lib', type=Path, help='Use only the exact original 647-object snapshot')
    p.add_argument('--jobs', type=int, default=1, help='Concurrent build modules')
    p.add_argument('--threads', type=int, default=2, help='Threads per Lean process')
    a = p.parse_args()
    a.work = a.work.resolve()
    require(a.jobs > 0 and a.threads > 0, 'Positive jobs and threads required')
    require(not (a.lib and a.action in ('all', 'build')), 'Use build/all without --lib')
    src, deps = sources(a)
    if a.action == 'verify':
        return
    if a.action == 'base':
        lean_base(a)
        return
    stage(a.work, src)
    if a.action == 'prepare':
        return
    builder = Builder(a)
    if a.action in ('all', 'build'):
        builder.build(deps)
    if not a.lib:
        builder.verify_build(src)
    if a.action in ('all', 'check', 'audit'):
        builder.check(extended=a.action != 'check')
    if a.action in ('all', 'replay'):
        builder.replay()
    print('Completed', a.action, 'using', a.work)


if __name__ == '__main__':
    if hasattr(sys.stdout, 'reconfigure'):
        sys.stdout.reconfigure(errors='backslashreplace')
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError, zipfile.BadZipFile) as error:
        sys.exit(str(error))

