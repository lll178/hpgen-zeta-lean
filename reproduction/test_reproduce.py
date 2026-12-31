"""Byte-level and scheduling tests. Run python -B reproduction/test_reproduce.py."""
import argparse
import contextlib
import io
import tempfile
from pathlib import Path
import unittest
import reproduce as r


class Tests(unittest.TestCase):
    def test_hunks(self):
        patch = b'--- a/f\n+++ b/f\n@@ -1,2 +1,3 @@\n top\n-old\n+new\n+\r\n'
        edits = r.patches(patch)['f']
        self.assertEqual(r.apply(b'top\nold\n', edits, 'f'), b'top\nnew\n\r\n')
        with self.assertRaises(ValueError):
            r.apply(b'top\nwrong\n', edits, 'f')

    def test_workdir(self):
        with tempfile.TemporaryDirectory() as tmp:
            dest = Path(tmp)
            (dest / 'existing').touch()
            with self.assertRaises(ValueError):
                r.stage(dest, {})

    def test_schedule(self):
        """Exercise real dependencies and cache edges with a stand-in compiler."""
        src, deps = r.sources(argparse.Namespace(gln=None, lib=None))
        self.assertEqual(len(deps), 647)
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(io.StringIO()):
            work = Path(tmp)
            r.stage(work, src)
            b = object.__new__(r.Builder)
            b.work, b.lib, b.logs, b.jobs = work, work/'lib', work/'logs', 3
            calls = []

            def fake(name, root):
                self.assertTrue(all((b.lib / r.filename(p, '.olean')).exists() for p in deps[name]))
                calls.append(name)
                out = b.lib / r.filename(name, '.olean')
                r.write(out, (root / r.filename(name)).read_bytes())
                return out
            b.compile = fake
            b.build(deps)
            self.assertEqual(len(calls), 647)
            self.assertEqual(calls[-1], 'GlnAssembly')
            b.verify_build(src)
            calls.clear()
            b.build(deps)
            self.assertEqual(calls, [])
            (b.lib / 'GlnAssembly.olean').write_bytes(b'corrupt')
            with self.assertRaises(ValueError):
                b.verify_build(src)
            b.build(deps)
            self.assertEqual(calls, ['GlnAssembly'])
            b.verify_build(src)


if __name__ == '__main__':
    unittest.main()
