"""Direct tests for the one-tip loss and the two interacting books."""
from basics import S, avoiding, cover, product, require, subsets, touch


def partner_test():
    universe = S(range(8))
    d = 0
    base = S((1, 2, 3))
    row = base | {d}
    examined = 0
    dangerous = 0
    for b in base:
        for e, f in ((4, 5), (5, 4)):
            first, second = base | {e}, base | {f}
            t = row - {b} | {e}
            for z in subsets(universe, 4):
                if not touch(z, t) or any(touch(z, a) for a in (row, first, second)):
                    continue
                for p in subsets(universe, 4):
                    if p == z or not touch(z, p) or touch(p, row) or touch(p, t):
                        continue
                    examined += 1
                    if touch(p, second):
                        require(e in z and f in z and d in z)
                        require(len(z & base) == 1 and b not in z)
                        require(p == z - {d} | {b})
                        dangerous += 1
    require(dangerous > 0)
    return examined, dangerous


def requests(u, v, a):
    return {t & v for x in v - u if touch(t := u - {a} | {x}, v)}


D, G = 0, 1
B, E, K = S((2, 3)), S((4, 5)), S((6, 7))
X, Y = B | {D, G}, E | {D, G}
FRONT = [B | {G, j} for j in E] + [E | {G, i} for i in B]
PROTECTED = [r | {G} for r in (B, E)]


def payment(tips):
    return set(PROTECTED + [S((D, G, i)) for i in tips])


def can_protect(u, a, r):
    # The outer two-mark row can pay both marks and its outgoing request.
    return requests(u, K | r, a) <= ({K | {i} for i in r} | {r | {D}})


def finish(u, i, j, w):
    p = u - {D} | {w}
    z, = u - {D, i, j}
    for side, other, point in ((B, E, j), (E, B, i)):
        t = side | {D, z}
        if not touch(p, t):
            k, = other - {point}
            triple = (p, t, side | {G, k})
            require(avoiding(triple))
            return triple
    raise ValueError("unhandled private choice")

def book_pairs():
    universe = S(range(12))
    count, forced, increases = 0, 0, 0
    for extra in (False, True):
        blocked = [X, Y, *FRONT]
        if extra:
            blocked += [B | K, E | K] + [K | {D, i} for i in B | E]
        for u in subsets(universe, 4):
            if any(touch(u, v) for v in blocked):
                continue
            for forbidden in (None, *sorted(u)):
                count += 1
                plans = []
                for a, paid in product(u - {forbidden}, (payment(B), payment(E))):
                    if extra and not (can_protect(u, a, B) or can_protect(u, a, E)):
                        continue
                    plans.append((a, (requests(u, X, a) | requests(u, Y, a)) - paid))
                if any(not missing for _, missing in plans):
                    continue
                forced += 1
                require(forbidden == D and D in u and G not in u)
                i, = B & u
                j, = E & u
                require((j, {B | {D}}) in plans and (i, {E | {D}}) in plans)
                others = [X, Y] + ([B | K, E | K] if extra else [])
                for w in (universe | {12}) - u:
                    p = u - {D} | {w}
                    if any(touch(p, v) for v in others):
                        continue
                    finish(u, i, j, w)
                    increases += 1
    require(forced > 0 and increases > 0)
    return count, forced, increases
