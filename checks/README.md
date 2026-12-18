# Scope of the local tests

Use Python 3.10 or later. Run `python3 -B checks/verify.py` from the repository root. The [driver](verify.py) executes [the checks](controls.py) twice with different hash seeds and compares the output to [the record](counts.txt). The negative controls require rejection of ten deliberately false local statements.

## Direct tests

- [basics.py](basics.py) lists the faces of a five-set and checks the cost of prescribing any two of them. It checks all distinct sets of up to three pair constraints, and tests the four-cycle boundary example for the deletion argument. For a fixed four-set with up to four owners, it enumerates mark pairs for the two fresh-tip rules in Section 5 with owners ordered by type. It tests the resulting private choices by direct intersection, without the directed tree test in the proof.
- [construct.py](construct.py) enumerates a second owner and its private option on eight points for the book calculation. For the mutual pair it fixes the normalized books, with or without the exceptional pair of Section 9. On twelve points it varies the weak row and its forbidden deletion, if any. It tests possible demands and follows every forced case through the exchange of Section 10, allowing a fresh thirteenth point. The tests include locally consistent data that need not occur in a maximum packing.
- [transfer.py](transfer.py) checks payments at a two-mark row, the overlaps used at the center of a star, the five replacements of Section 13 and the graph step of Section 16 on all labelled graphs of order six. The graph argument for arbitrary order is in the article.

These are checks of limited statements. No conclusion in the new reduction depends on the number of cases tested here. For the earlier computer-assisted result used at the end of the proof, see [the separate source and verification instructions](https://github.com/Javilop/erdos-719-twenty-one/tree/d1c9acaa57a057d07856ca05bff1587b2617641f).
