"""Run independent checks of the local parts of the argument."""
from basics import S, fresh_group, require, top_and_pairs, two_leaves
from construct import book_pairs, partner_test
from transfer import full_graph, paired_cycles, powers_and_requests


def negatives():
    # Corrupted checkpoints must be detected even with assertions disabled.
    from basics import avoiding, cover, touch
    from construct import B, D, E, G, K, X, Y, payment, requests
    probes = [
        lambda: require(avoiding([X, X])),
        lambda: require(not avoiding([X, Y])),
        lambda: require(cover([X, Y], [X & Y | {2}])),
        lambda: require(cover([B | {D, 9}], payment(B))),
        lambda: require(cover([E | {D, 9}], payment(E))),
        lambda: require(touch(B | K, E | K)),
        lambda: require(len(requests(S((0, 2, 4, 8)), X, 4)) == 1),
        lambda: require(not touch(B | {D, G}, B | {D, 6})),
        lambda: require(avoiding([B | {D, G}, B | {G, 4}])),
        lambda: require(avoiding([E | {D, G}, E | {G, 2}])),
    ]
    for p in probes:
        try:
            p()
        except ValueError:
            continue
        raise ValueError("altered checkpoint accepted")
    return len(probes)


if __name__ == "__main__":
    print("Two prescriptions, pair patterns:", *top_and_pairs())
    print("Fresh-tip menus with common target:", fresh_group())
    print("Blocked two-leaf menus:", two_leaves())
    print("One-book tests, dangerous configurations:", *partner_test())
    print("Book plans, forced shapes, increases:", *book_pairs())
    print("Two-cycle increases:", paired_cycles())
    print("Local payments:", powers_and_requests())
    print("Six-vertex graphs:", full_graph())
    print("Rejected altered checkpoints:", negatives())
