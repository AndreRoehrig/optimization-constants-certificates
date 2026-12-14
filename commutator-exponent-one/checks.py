"""Exact finite checks for PROOF.md. Run with uv run --no-project checks.py.

The exact rational gap estimates justify sharing the update across M arms.
The matrix tests use two prime fields and four arms to check the identities
at small sizes. The uniform contraction bound for arbitrary K uses many more
arms in the proof. We include the boundary of each finite example in the
calculation and compare it with a direct product of the two large block matrices.
"""
from fractions import Fraction as Q
from math import prod

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def block(K, arms):
    """K forward steps per arm. All returns on an arm share one forward path."""
    labels = [Q(2)] + [-2*j-Q(i, arms) for i in range(arms) for j in range(1, K+1)]
    cycles = [[0] + list(range(1+i*K, 1+i*K+j))
              for i in range(arms) for j in range(1, K+1)]
    assert len(set(labels)) == len(labels)
    for c in cycles:
        for x in c:
            assert all(1 <= abs(labels[x]-labels[y]) <= 4*K+4 for y in c if x != y)
    return labels, cycles


def inv(x):
    return pow(x, -1, p)


def plus(*mats):
    out = {}
    for mat in mats:
        for key, v in mat.items():
            out[key] = (out.get(key, 0) + v) % p
    return {k: v for k, v in out.items() if v}


def scale(c, mat):
    return {k: v*c % p for k, v in mat.items() if v*c % p}


def mm(a, b):
    rows = {}
    for (i, j), v in b.items():
        rows.setdefault(i, []).append((j, v))
    out = {}
    for (i, k), x in a.items():
        for j, y in rows.get(k, ()):
            out[i, j] = out.get((i, j), 0) + x*y
    return scale(1, out)


def diag(vals):
    return {(i, i): x % p for i, x in enumerate(vals) if x % p}


def at(a, i):
    return a.get((i, i), 0)


def conv(a, b, n):
    return [plus(*(mm(a[r], b[m-r]) for r in range(m+1))) for m in range(n+1)]


def normal(a, b, order):
    # Construct one side of (6) with (7), then multiply both sides directly.
    u = diag(a)
    G, L = [diag([1] * len(a))], [u]
    for m in range(1, order+1):
        step = mm(b, G[m-1])
        deriv = scale((m-2)*t, G[m-2]) if m >= 3 else {}
        l = {(i, j): x for (i, j), x in step.items() if i == j}
        rem = plus(step, scale(-1, deriv),
                   *(scale(-1, mm(G[m-r], L[r])) for r in range(1, m)))
        g = {(i, j): x * inv(a[j]-a[i]) % p for (i, j), x in rem.items() if i != j}
        G.append(g)
        L.append(l)
        assert plus(mm(u, g), step, scale(-1, deriv)) == plus(
            *(mm(G[m-r], L[r]) for r in range(m+1)))
    return G, L


def check(K, n, two_levels):
    global t
    t = inv(n)
    arms = 4
    labels, cycles = block(K, arms)
    a = [x.numerator * inv(x.denominator) % p for x in labels]
    width = len(a)
    assert len(set(a)) == width
    # The root is a v center. For the two-level test all of its children
    # become w centers. Vertex numbers >= width are the outer boundary.
    stars = [(0, cycles)]
    if two_levels:
        for parent in range(1, width):
            ids = [parent] + list(range(len(a), len(a)+width-1))
            a.extend((-x) % p for x in a[1:width])
            stars.append((1, [[ids[j] for j in c] for c in cycles]))
    side = [{}, {}]
    for s, lists in stars:
        for c in lists:
            for i, j in zip(c, c[1:]):
                side[s][j, i] = 1
    N = len(a)
    I, u = diag([1]*N), diag(a)
    interior = width if two_levels else 1
    for k in range(2, K+2):
        old = [normal(a, b, k)[1] for b in side]
        predicted = [[0]*N for _ in side]
        for s, lists in stars:
            y = lists[0][0]
            # Directly subtract the two block values, including all already
            # assigned edge contributions from the preceding level.
            gap = (at(old[0][k], y) - at(old[1][k], y) + int(k == 2)
                   + predicted[0][y] - predicted[1][y])
            amount = -gap if s == 0 else gap
            for c in lists:
                if len(c) != k:
                    continue
                den = {i: prod(a[i]-a[j] for j in c if j != i) % p for i in c}
                weight = amount * inv(arms) * den[y] % p
                if weight:
                    side[s][y, c[-1]] = weight
                for i in c:
                    predicted[s][i] += weight * inv(den[i])
        new = [normal(a, b, k)[1] for b in side]
        for s in (0, 1):
            assert old[s][:k] == new[s][:k]
            assert plus(old[s][k], diag(predicted[s])) == new[s][k]
        assert all((at(new[0][k], i) - at(new[1][k], i) + int(k == 2)) % p == 0
                   for i in range(interior))

    v, w = side
    A, lv = normal(a, v, n)
    B, lw = normal(a, w, n)
    delta = [plus(lv[m], scale(-1, lw[m]), I if m == 2 else {}) for m in range(n+1)]
    assert all(not any(i < interior for i, j in d) for d in delta[:K+2])
    assert delta[2]  # finite-dimensional trace obstruction is visible
    if not two_levels:
        print(f"  K={K}, n={n}, single block of size {N}, all cycle changes checked")
        return

    # Cancel only degrees above K. The rest is known on the boundary.
    # Compute exp(P) from R' = P' R, and a right inverse of B recursively.
    R, Bi = [I], [I]
    for m in range(1, n+1):
        R.append(scale(n*inv(m), plus(*(mm(delta[j+2], R[m-j])
                                        for j in range(K, min(m, n-2)+1)))))
        Bi.append(scale(-1, plus(*(mm(B[j], Bi[m-j]) for j in range(1, m+1)))))
    assert conv(Bi, B, n) == [I]+[{}]*n
    assert any(R[1:])
    AR = conv(A, R, n)
    F = conv(AR, Bi, n)
    defect = conv(conv(AR, delta[:K+2]+[{}]*(n-K-1), n), Bi, n)
    for m in range(1, n+1):
        actual = plus(mm(u, F[m]), scale(-1, mm(F[m], u)),
                      mm(v, F[m-1]), scale(-1, mm(F[m-1], w)),
                      scale(1-(m-2)*t, F[m-2]) if m >= 2 else {})
        assert actual == defect[m]
        assert all(i >= interior for i, j in actual)
    # Directly form both scaled nN by nN matrices and multiply. The
    # arbitrary nonzero similarity ratio tests every block exponent.
    q = 7
    D, X = {}, {}

    def insert(matrix, i, j, factor, block):
        coeff = factor * pow(q, i-j, p) % p
        for (r, c), x in block.items():
            key = i*N+r, j*N+c
            matrix[key] = (matrix.get(key, 0) + coeff*x) % p

    for i in range(n):
        if i > 0:
            insert(D, i, i-1, n, u)
            insert(X, i, i-1, 1, I)
        if i+1 < n:
            insert(D, i, i+1, i+1, I)
        insert(D, i, i, n, v)
        insert(X, i, n-1, -1, F[n-i])
        insert(D, i, n-1, -n, mm(F[n-i], u))
    actual = plus(mm(D, X), scale(-1, mm(X, D)), scale(-1, diag([1]*(n*N))))
    expected = {}
    for i in range(1, n):
        insert(expected, i, n-1, -n, defect[n-i+1])
    corner = plus(mm(F[n], w), scale(-1, mm(v, F[n])), scale(-t, F[n-1]))
    insert(expected, 0, n-1, n, corner)
    assert actual == scale(1, expected)
    assert any(i < N for i, j in actual)
    assert any(i >= N for i, j in actual)
    assert all(i < N or i % N >= interior for i, j in actual)
    print(f"  K={K}, n={n}, two levels, {n*N} x {n*N} commutator checked"
          f" including the boundary and corner ({(n-1)*interior} clean rows)")


if __name__ == "__main__":
    for p in (998244353, 1004535809):
        print(f"Field modulo {p}")
        check(2, 7, True)
        check(6, 9, True)
        check(8, 10, False)
        check(12, 16, False)
    print("All finite checks passed. See PROOF.md for the infinite argument.")
