"""Crosses between paired cycles and local costs."""
from basics import S, avoiding, combinations, cover, product, require, subsets, touch


def paired_cycles():
    # Two petals A, P with common cores K,L. The clean crosses use different
    # points of P. Check the five replacements by literal set intersections.
    k, ell, a, p = [S((i, i + 1)) for i in range(0, 8, 2)]
    rows = (k | a, ell | a, k | p, ell | p)
    require(avoiding(rows))
    checked = 0
    for g, h, x, y, b, u in product(k, ell, a, a, p, k):
        c, = p - {b}
        proposed = (k | {x, b}, ell | {y, c}, k | {h, c}, ell | {g, b}, a | {h, u})
        require(avoiding(proposed))
        owners = [{i for i, t in enumerate(rows) if touch(t, r)} for r in proposed]
        require(owners == [{0, 2}, {1, 3}, {2}, {3}, {0, 1}])
        checked += 1
    return checked


def powers_and_requests():
    # V=0123 with tip 4. Every request is a face of V.
    v = S(range(4))
    h = 4
    j = v | {h}
    full = subsets(j, 4)
    triples = subsets(j, 3)
    checked = 0
    for a in subsets(v, 2):
        private = [v - {b} | {h} for b in a]
        extras = [v - {b} | {h} for b in v - a]
        require(cover(extras, [a | {h}]))
        for req in subsets(v, 3):
            require(cover([v] + private, [req, v - a | {h}]))
            for protect in a:
                selected = {req, v - {protect}}
                require(any(cover(full, selected | set(tail))
                            for tail in combinations(triples, 3 - len(selected))))
                checked += 1
        require(cover([v] + private, [v - {b} for b in a]))
    for missing in v:
        three = [v - {b} for b in v - {missing}]
        for face in triples:
            require(cover(full, three + [face]) == (missing not in face))
            checked += 1
    return checked


def full_graph():
    # How many rows can be incident to an edge if no path-forest
    # with three edges exists? Enumerate the graphs on six points,
    # including isolated points. The proof in the paper handles every order.
    checked = 0
    bad = 0
    edges = subsets(range(6), 2)
    for mask in range(1 << len(edges)):
        graph = [e for i, e in enumerate(edges) if (mask >> i) & 1]
        checked += 1
        if not graph or len(S.union(*graph)) <= 4 or S.intersection(*graph):
            continue
        def forest(three):
            return len(S.union(*three)) >= 4 and not S.intersection(*three)
        if not any(forest(three) for three in combinations(graph, 3)):
            bad += 1
    require(bad == 0)
    return checked
