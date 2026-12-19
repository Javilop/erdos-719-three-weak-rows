# Three weak rows in Lean 4

The [article](paper.pdf) concerns a finite family F of four-element sets. A packing M is a subfamily with no repeated triple. Choose any packing of largest size m. A member of F outside M is private to a row of M if it shares a triple with just that row. A weak row has at most one private member. Write p for the number of weak rows.

## What is proved

Import `DobBridge` and use the namespace `Sauer.Rigidity`.

- [RigLiteral](formal/RigLiteral.lean) defines `Largest`, `replacements` and `weakRows` in terms of actual triples. The equivalences `shares_iff`, `largest_iff` and `Data.literal` connect them to the predicates used inside the proof.
- [DobTheorem](formal/DobTheorem.lean) gives Theorem 1 of the article as `three_weak_rows`. There is a cover of F by at most 3m + max(0, p − 3) triples. The subtraction inside the bound in Lean is subtraction on natural numbers.
- In the same file, `with_weak_row` strengthens the bound to 3m + p − 3 whenever p is positive. In particular one weak row gives a saving of two below 3m, and two weak rows give a saving of one.
- [DobPaper](formal/DobPaper.lean) collects the strengthened result and the equality statement in `rigidity_double`. When p ≤ 2 the minimum cover size is 3m precisely for a union of m complete five-point blocks whose supports meet pairwise in at most two points. [RigBlocks](formal/RigBlocks.lean) spells out `BlockFamily`. The proposition `Optimal` asserts existence at the stated cost and a lower bound for all covers.
- `cover_at_most_three` states the bound 3m for p ≤ 3. Its application `erdos_719_three_weak` proves the decomposition in Section 19. Given a triple system H, form all its tetrahedra. If some largest packing of these tetrahedra has at most three weak rows, H decomposes into individual triples and tetrahedra with at most the extremal number of edges in a tetrahedron-free triple system on the same number of vertices.
- [DobBridge](formal/DobBridge.lean) states `erdos_719_three_restricted` with the quantifiers and conclusion from [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/7f9b65c76dcfa68df420cf2418345bcdad40c19d/FormalConjectures/ErdosProblems/719.lean). It adds two hypotheses, rank three and the existence of the stated packing. The [comparison script](ci/upstream.py) checks five upstream definitions verbatim and the statement with precisely these hypotheses inserted, normalizing whitespace in the latter comparison.

## An alternative proof

The written proof uses a reduction to packings of size at most 21. The formal proof bypasses that finite calculation and proves a stronger inequality. This checks the statement of Theorem 1 and its application by a different argument. It does not certify every intermediate calculation of the article.

1. Delete the neighbourhoods of all but one weak row, paying at most four triples each. The proof of `Data.weak_double` in [DobFinish](formal/DobFinish.lean) arranges the accounting. The key step is `Data.singleton_double`. A largest packing with just one weak row admits a cover with a saving of two triples below 3m.
2. Remove that weak row and its neighbourhood for the analysis. [RigWeak](formal/RigWeak.lean) describes the residue. Every remaining row has at least two private members. The proof of `Residue.rich_double` first takes any saving of three in the residue. If none is available, the private members determine three alternatives.
3. When each row has at least two marks, [DobOrderly](formal/DobOrderly.lean) reduces the transfer rules to the conditions of [DobOrder](formal/DobOrder.lean). Otherwise [DobPlan](formal/DobPlan.lean) reduces the situation to a single book or a pair of interacting books. Here a book is a row whose private replacements all pass through one triple.
4. [DobPlanSolo](formal/DobPlanSolo.lean) handles the single book. In the paired case [DobDockCover](formal/DobDockCover.lean) defines the obstruction `Shortfall`. [DobDockApart](formal/DobDockApart.lean) rules it out.
5. The all-rich bound and the cost of the block families use [RigEquality](formal/RigEquality.lean). [Decomposition](formal/Decomposition.lean) converts the packing and cover bounds into a partition and the required extremal estimate.


## Reproduce from a clean checkout

Use Lean and Mathlib v4.33.1 with Git, curl and Python 3.10 or later. The dependency fetch checks out the precise revisions in the manifest and expects a fresh package directory. The [workflow](.github/workflows/verify.yml) installs Lean on Ubuntu using the pinned helper in `ci`. With the same toolchain available locally, run the following from the repository root.

```bash
sha256sum --check SHA256SUMS
python3 -B ci/upstream.py --upstream
python3 -B ci/fetch.py
cd formal
lake exe cache get $(cat MathlibModules.txt)
lake build --wfail
lake env lean -DwarningAsError=true Audit.lean > ../axioms.txt
python3 -B ../ci/upstream.py --axioms ../axioms.txt
lake env leanchecker --fresh -v Audit
cd ..
python3 -B ci/negative-lean.py
python3 -B checks/verify.py
```

On macOS, `shasum -a 256 -c SHA256SUMS` performs the hash check. For offline statement comparison, `python3 -B ci/upstream.py --source-dir DIR` reads the pinned upstream copies of `719.lean` and `Finite.lean` in DIR and checks their digests.

There are 184 local Lean files including the audit. The axiom check requires exactly 756 individual reports and permits only `propext`, `Classical.choice` and `Quot.sound`. The fresh kernel replay is a separate step. The [signature tests](ci/negative-lean.py) first compile twelve unchanged uses of the theorems and then require a type mismatch for each of twelve targeted edits. A rejection shows that the original proof term fails to establish the edited statement. It does not by itself refute that statement.

The [Python checks](checks/README.md) independently test the cover construction and include their own ten negative controls. The formal proof does not assume any output of those checks.
