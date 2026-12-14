"""Finite cross-checks for the one-sided Gram theorem. No external inputs."""
from fractions import Fraction
from math import isqrt

if not __debug__:
    raise RuntimeError("Enable Python assertions.")


def matrix(a, A, B):
    """All-positive corner and one-based positions, as in the article."""
    def circ(S, i, direction):
        return [1 - 2 * (1 + direction * (j - i) % a in S) for j in range(a)]

    return ([[1] * (2*a+2), [1, 1] + [1]*a + [-1]*a]
            + [[1, 1] + circ(A, i, 1) + circ(B, i, 1) for i in range(a)]
            + [[1, -1] + circ(B, i, -1) + [-x for x in circ(A, i, -1)]
               for i in range(a)])


def det_abs(X):
    rows = [list(map(Fraction, row)) for row in X]
    answer = 1
    for i in range(len(rows)):
        j = next(j for j in range(i, len(rows)) if rows[j][i])
        rows[i], rows[j] = rows[j], rows[i]
        answer *= rows[i][i]
        for j in range(i+1, len(rows)):
            q = rows[j][i] / rows[i][i]
            rows[j] = [x - q*y for x, y in zip(rows[j], rows[i])]
    return abs(answer)


def check_axis(X, a):
    # Normalization by the first ordinary coordinate of each block.
    n = 2*a+2
    G = [[sum(x*y for x, y in zip(r, s)) for s in X] for r in X]
    assert all(G[i][j] == 0 for i in range(a+2) for j in range(a+2, n))
    for start in (2, a+2):
        ordinary = range(start, start+a)
        signs = [G[start][i]//2 if i != start else 1 for i in ordinary]
        assert all(abs(x) == 1 for x in signs)
        assert all(G[i][j]*x*y == 2 + 2*a*(i == j)
                   for i, x in zip(ordinary, signs) for j, y in zip(ordinary, signs))
        if start == 2:
            u = [G[0][i]*x for i, x in zip(ordinary, signs)]
            v = [G[1][i]*x for i, x in zip(ordinary, signs)]
            assert G[0][1] == 2 and u == v and sum(u) == 0
            assert all(abs(t) == 2 for t in u)


for a, A, B in [
    (10, {1, 2, 3, 5, 7}, {1, 2, 3, 5, 8}),
    (34, {1,2,3,4,7,9,11,15,16,17,20,23,25,26,31,32,33},
     {1,3,5,7,15,16,17,18,20,21,23,24,27,28,30,31,32}),
]:
    X = matrix(a, A, B)
    check_axis(X, a)
    check_axis(list(zip(*X)), a)
    assert det_abs(X) == 2*(2*a)**(a+1)
    print("PASS both Gram matrices and absolute determinant at order", 2*a+2)

for a in range(6, 203, 4):
    viable = set()
    for h in range(isqrt(a)+1):
        P = a*(a-h*h)
        for M in range(1, isqrt((a+2)*P//(a*a))+1):
            if P > (a+2)*M*M:
                continue
            assert P != (a+2)*M*M
            assert 2*M < a and M*(M-1) < a
            for d in range(1, M):
                r = M-d
                assert 2*(a+1-d)*M > 2*r+a*d
                assert a*M > 2*r+a*d
            # D=2M gives the following necessary bounds on the energy.
            if 0 <= a*M*M-P <= 2*M*(M-1):
                viable.add((h, M))
    expected = {(h, m) for h in range(1, isqrt(a)+1)
                for m in range(1, isqrt(a)+1) if h*h+m*m == a}
    assert viable == expected
    assert all(isqrt(a**4-c*c)**2 != a**4-c*c for c in range(2, 2*a+1, 2))
    if a in (10, 34, 38, 46):
        print("order", 2*a+2, "arithmetic candidates", sorted(viable))
print("PASS arithmetic checks at 50 values of a from 6 to 202")
