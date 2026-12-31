"""Numerical consistency checks for paper equations (20)--(26).
Run with Python 3.9+. No downloads or nonstandard modules.
Finite double-precision tests, not proof of any infinite identity.
"""
from math import log, pi, fsum, prod
from cmath import exp

EULER = 0.5772156649015328606
N, M = 20000, 400000
F0 = 2 + EULER - log(4*pi)


def mangoldt(n):
    table = [0.0] * (n + 1)
    seen = bytearray(n + 1)
    for p in range(2, n+1):
        if seen[p]:
            continue
        for k in range(p, n+1, p):
            seen[k] = 1
        j = p
        while j <= n:
            table[j] = log(p)
            j *= p
    return [(i, v) for i, v in enumerate(table) if v]


def scalar(s, powers):
    # s an odd integer. Route 1 integrates the translates in (4),(5).
    a = s - 0.5
    psi = -EULER - 2*log(2) + fsum(1/(k + 0.5) for k in range((s-1)//2))
    z = fsum(n**(-s) for n in range(1, N+1))
    dz = -fsum(log(n)*n**(-s) for n in range(1, N+1))
    logq = 1/(s-1) - 2/s + dz/z
    m = 3/s + (psi - log(pi))/2 + logq
    # Route 2 uses the ordinary-prime-power Dirichlet series in Vo's G.
    mp = fsum(v*k**(-s) for k, v in powers)
    gv = (1/s + 1/(s-1) + (psi-log(pi))/2 - mp)/(2*a)
    # Route 3 integrates the Riesz ramps and the convergent series for U(y).
    # The integral of U(y)*y^(-s-1) is summed independently of digamma.
    u = fsum(1/((2*k)*(2*k+1)*(2*k+s)) for k in range(1, M+1))
    j = (mp/(s*(s-1)) - 1/(s-1)**2 +
         (1+EULER)/(s-1) - log(2*pi)/s + u)
    return a, m, gv, j


def check(label, errors, tol):
    err = max(errors)
    print(f"{label:<46s} max abs error {err:.3e}    tolerance {tol:.1e}")
    if not err < tol:
        raise ArithmeticError(label)


def inputs():
    powers = mangoldt(N)
    data = [scalar(s, powers) for s in (5, 7, 9, 11)]
    check("(20) integer and prime-power m", [abs(m - 2*a*g) for a,m,g,j in data], 1e-12)
    check("(21) Riesz integral and integer m",
          [abs(m - (a*F0 + (0.25-a*a)*j)) for a,m,g,j in data], 1e-9)
    errors = []
    for a,m,g,j in data:
        for b,n,k,h in data:
            hp = (m+n)/(a+b)
            vo = (2*a*g+2*b*k)/(a+b)
            hh = F0 + (0.5-a)*j + (0.5-b)*h + (0.5-a)*(0.5-b)*(j+h)/(a+b)
            errors.extend((abs(vo-hp), abs(hh-hp)))
    check("(22) common input Gram, 16 pairs", errors, 1e-10)


def model():
    # Synthetic signed data include two multiple atoms. No zeta zero table.
    pos = [(1.75, 2), (4.25, 1), (7.5, 3)]
    full = [(t*sign, n) for t,n in pos for sign in (-1, 1)]
    coords = [t for t,n in full for _ in range(n)]
    compact = [1/(t*t+0.25) for t in coords]
    def V(a,t,n):
        return (n/(t*t+0.25))**0.5*(0.5-1j*t)/(a-1j*t)
    errors = []
    for a in (-3,0,1.1,2):
        for b in (-2,0,1.1,3):
            val = sum(V(a,t,n).conjugate()*V(b,t,n) for t,n in full)
            target = fsum(2*n*(a*b+t*t)/((a*a+t*t)*(b*b+t*t)) for t,n in pos)
            errors.append(abs(val-target))
            for t,n in full:
                va,vb = V(a,t,n), V(b,t,n)
                errors.append(abs(-1j*(a*va-b*vb) - t*(va-vb)))
    check("(23) finite single layer, including b=-a", errors, 1e-13)
    check("(24) shifted inverse square",
          [abs(w - (1/t)**2/(1+(1/t)**2/4)) for t,w in zip(coords,compact)],1e-14)
    check("(25) finite trace",
          [abs(sum(w*exp(1j*t*u) for t,w in zip(coords,compact)) -
               sum(n*exp(1j*t*u)/(0.25+t*t) for t,n in full)) for u in (0,0.1,-2)],1e-13)
    def d(z):
        return prod((1-z/t)*exp(z/t) for t in coords)
    check("(26) finite determinant",
          [abs(prod(1-(z*z+0.25)*w for w in compact) - (d(z)/d(0.5j))**2)
           for z in (0,0.5j,1+0.25j,1.75,-2-1j)],1e-12)


if __name__ == "__main__":
    print(f"Arithmetic truncations N={N}, M={M}. Synthetic checks start at (23).")
    inputs()
    model()

