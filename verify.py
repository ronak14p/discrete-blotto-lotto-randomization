"""Independent matrix certificates and exhaustive finite-ticket checks."""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement

if not __debug__:
    raise RuntimeError("Run without -O so all assertions are checked")


def greedy(seq, length):
    chosen = []
    for x in seq:
        if not chosen or abs(x - chosen[-1]) >= length:
            chosen.append(x)
    return chosen


def path(m, a, v, n=None):
    z = [Q(0)]
    for _ in range(m):
        t = 1 - v + a*z[-1]
        if n is not None:
            t = Q((n*t).__floor__(), n)
        z.append(min(Q(1), t))
    return z


def check(b, d, menu, a):
    # Raw two-front scores in units of 1/q. Ties go to the larger army.
    u, q = a.numerator, a.denominator
    cols = range(b+d+1)
    mat = {x: [u*(x > y) + q*(b-x > b+d-y) for y in cols] for x in menu}
    high = greedy(reversed(menu), d+1)
    low = greedy(menu, d+1)
    m = len(high)
    assert len(low) == m
    weights = [u**i*q**(m-i-1) for i in range(m)]
    D = sum(weights)
    value = 1-Q(q**(m-1), D)
    # Exact matching primal and dual payoffs against the whole matrix.
    assert min(Q(sum(w*mat[x][y] for w, x in zip(weights, high)), D*q)
               for y in cols) == value
    assert max(Q(sum(w*mat[x][y+d] for w, y in zip(weights, low)), D*q)
               for x in menu) == value

    def attain(v, n=None):
        z = path(m, a, v, n)
        assert z[-1] == 1
        p = [r-l for l, r in zip(z, z[1:])]
        assert p == sorted(p, reverse=True) and min(p) >= 0
        assert n is None or all((w*n).denominator == 1 for w in p)
        assert min(sum(w*mat[x][y] for w, x in zip(p, high))/q
                   for y in cols) >= v

    for j in range(5):
        attain(value*j/4)
    if b > 4:
        return 0, 0
    # Enumerate all window unions. Minimum covering number by brute force over
    # arbitrary windows, independent of the greedy packing calculation.
    masks = [{x for x in menu if y <= x <= y+d} for y in range(b+1)]
    covers = {}
    for k in range(m+1):
        for group in combinations(masks, k):
            covers.setdefault(frozenset().union(*group), k)
    assert covers[frozenset(menu)] == m
    draws = targets = 0
    for n in range(1, 8):
        best = -1
        for draw in combinations_with_replacement(menu, n):
            score = min(sum(mat[x][y] for x in draw) for y in cols)
            best = max(score, best)
            z = path(m, a, Q(score, n*q), n)
            for union, k in covers.items():
                assert sum(x in union for x in draw) <= n*z[k]
            draws += 1
        for j in range(n*u+1):
            v = Q(j, n*q)
            assert (path(m, a, v, n)[-1] == 1) == (j <= best)
            if j <= best:
                attain(v, n)
            targets += 1
        assert (Q(best, n*q) == value) == (n % D == 0)
    return draws, targets


games = draws = targets = 0
for b in range(1, 8):
    for d in range(1, 5):
        for size in range(1, b+2):
            for menu in combinations(range(b+1), size):
                for a in [Q(1), Q(1, 2), Q(2, 3), Q(3, 4)]:
                    r, t = check(b, d, menu, a)
                    games += 1
                    draws += r
                    targets += t
assert path(3, Q(2, 3), Q(11, 21), 7) == [Q(x, 7) for x in (0, 3, 5, 6)]
assert path(3, Q(2, 3), Q(10, 21), 7) == [Q(x, 7) for x in (0, 3, 5, 7)]
assert path(3, Q(2, 3), Q(10, 19)) == [Q(x, 19) for x in (0, 9, 15, 19)]
assert path(3, Q(2, 3), Q(1, 2)) == [Q(0), Q(1, 2), Q(5, 6), Q(1)]
# Half ties, budgets 1 and 2, equal weights.
def split(x, y):
    return Q(int(x > y)) + Q(int(x == y), 2)


half = [[split(x, y) + split(1-x, 2-y) for y in range(3)] for x in range(2)]
assert max(row[1] for row in half) == Q(1, 2)
assert [sum(col)/2 for col in zip(*half)] == [Q(3, 4), Q(1, 2), Q(3, 4)]
print(f"PASS {games} matrix games, {draws} ticket lotteries, {targets} ticket thresholds")


def check_table():
    """Compare the printed table with unrestricted enumeration of ticket lists."""
    from pathlib import Path
    import re

    tex = Path(__file__).with_name("main.tex").read_text(encoding="utf-8")
    rows = re.findall(r"\\ticketrow\{(\d+)\}\{([0-9/]+)\}\{([0-9/]+)\}", tex)
    printed = {int(n): (Q(v), Q(r)) for n, v, r in rows}
    assert len(rows) == len(printed) == 25
    # In thirds of one field, computed from both army allocations.
    columns = [[2*(x > j) + 3*(4-x > 5-j) for x in range(5)] for j in range(6)]
    # Printed strategies on the separated allocations 4, 2, 0.
    for n, weights in enumerate([(1, 1, 1), (2, 1, 1), (2, 2, 1),
                                 (3, 2, 1), (3, 2, 2)], start=3):
        assert sum(weights) == n
        guarantee = min(sum(w*col[x] for w, x in zip(weights, (4, 2, 0)))
                        for col in columns)
        assert Q(guarantee, 3*n) == printed[n][0]
    failures, exact, count = [], [], 0
    for n in range(1, 26):
        best = -1
        for draw in combinations_with_replacement(range(5), n):
            count += 1
            best = max(best, min(sum(col[x] for x in draw) for col in columns))
        value, rounded = Q(best, 3*n), Q(30*n // 19, 3*n)
        assert printed[n] == (value, rounded), (n, value, rounded)
        assert value <= rounded <= Q(10, 19)
        assert path(3, Q(2, 3), value, n)[-1] == 1
        assert path(3, Q(2, 3), value + Q(1, 3*n), n)[-1] < 1
        if n < 3:
            assert value <= (Q(0) if n == 1 else Q(2, 5)) < rounded
        if value < rounded:
            failures.append(n)
        if value == Q(10, 19):
            exact.append(n)
    assert failures == [1, 2, 7, 11, 14, 16, 20, 21]
    assert exact == [19]
    print(f"PASS N=1..25 table, {count} ticket multisets, unrestricted value only at N=19")
    print("PASS N=1,2 fail by support, N=3..6 attain rounding, "
          "N=7 first failure with N >= m=3 (10/21 < 11/21 < 10/19)")


check_table()
