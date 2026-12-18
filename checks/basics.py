"""Small unlabelled rules tested on labelled sets. No graph library required."""
from itertools import combinations, product

S = frozenset


def subsets(a, k):
    return [S(b) for b in combinations(sorted(a), k)]


def touch(a, b):
    return len(a & b) >= 3


def avoiding(f):
    return all(not touch(a, b) for a, b in combinations(f, 2))


def cover(f, triples):
    return all(any(t <= a for t in triples) for a in f)


def require(ok):
    if not ok:
        raise ValueError("configuration check failed")


def top_and_pairs():
    j = S(range(5))
    full = subsets(j, 4)
    triples = subsets(j, 3)
    both = 0
    for gs in combinations(triples, 2):
        require(any(cover(full, gs + (t,)) for t in triples))
        both += 1
    patterns = 0
    cuts = subsets(j, 2)
    for n in range(4):
        for edges in combinations(cuts, n):
            states = [v for v in full if sum(e <= v for e in edges) <= 1]
            require(states)
            for v in states:
                needed = [g for g in triples if g <= v and any(e <= g for e in edges)]
                require(len(needed) <= 2)
                require(any(cover(full, needed + list(a))
                            for a in combinations(triples, 3 - len(needed))))
            patterns += 1
    require(not any(sum(e <= v for e in map(S, ((0, 1), (1, 2), (2, 3), (3, 0)))) <= 1
                    for v in full))
    return both, patterns


def options(t, row, marks, h):
    return [p for d in marks if not touch(t, p := (row - {d}) | {h})]


def fresh_group():
    # Up to three two-mark senders to the same four-set, plus full rows.
    t = S(range(4))
    h = 8
    rows = [t - {i} | {4 + i} for i in t]
    checked = 0
    for n in range(1, 5):
        for q in range(1, min(n, 3) + 1):
            for m in product(*(subsets(row, 2) for row in rows[:q])):
                if len(set(m)) < q or len(S.union(*m)) > 3:
                    continue
                choices = [options(t, row, m[i] if i < q else row, h)
                           for i, row in enumerate(rows[:n])]
                # Direct set intersections, without testing for trees.
                require(any(avoiding((t,) + pick) for pick in product(*choices)))
                checked += 1
    return checked


def two_leaves():
    t = S(range(4))
    r, s = t - {0} | {4}, t - {1} | {5}
    blocked = 0
    for n in range(2, 5):
        for a, b in product(subsets(r, 2), subsets(s, 2)):
            choices = [options(t, r, a, 8), options(t, s, b, 8)]
            choices += [options(t, v, v, 8)
                        for i in range(2, n) for v in [t - {i} | {4 + i}]]
            if not any(avoiding((t,) + pick) for pick in product(*choices)):
                require(r - a == s - b and 4 in a and 5 in b)
                blocked += 1
    require(blocked > 0)
    return blocked
