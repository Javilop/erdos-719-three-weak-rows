# Three weak rows in triple covers

[Article](paper.pdf) · [LaTeX](paper.tex) · [Lean proof](LEAN.md) · [Local checks](checks/README.md) · [GitHub Actions](https://github.com/Javilop/erdos-719-three-weak-rows/actions/workflows/verify.yml)

For a finite family of four-element sets, take a maximum packing $M$ with no repeated triple. Write $m=|M|$. A member outside $M$ is private to a packed row if that row is the only one with which it shares a triple. Let $p$ count the rows with at most one private member each. The minimum size of a triple cover satisfies

$$\tau\le 3m+\max(0,p-3).$$

Thus three times the packing size suffices when some maximum packing has at most three such rows. The number of points and the packing size are unrestricted. This extends [the two-row result](https://github.com/Javilop/erdos-719-rigidity/blob/a08b8176c17f60a4978d1a7f1ff8f3de2bec83d9/paper.pdf).

## Where the bound comes from

- Sections 3–10 control private replacements through a single face, including a pair of rows whose replacements interfere.
- Sections 11–14 bound the number of incomplete five-point supports. Two disjoint transfer cycles would give five mutually avoiding members in place of four.
- Sections 15–18 use the three weak rows together to remove a full support or bound the entire packing by 21 in a minimal obstruction. The [small packing theorem](https://github.com/Javilop/erdos-719-twenty-one/blob/d1c9acaa57a057d07856ca05bff1587b2617641f/paper.pdf) rules this out.
- Section 19 gives the resulting sufficient condition for [Erdős Problem 719](https://www.erdosproblems.com/719) in rank three. This is a partial result. The hypothesis on $p$ is essential to the scope of the deduction.

## Verification

The [formal proof](formal/DobTheorem.lean) gives Theorem 1 and the [application in rank three](formal/DobPaper.lean) by a different route. When $p$ is positive, it sharpens the cover bound to $3m+p-3$. For $p$ at most two it also characterizes equality at $3m$. The Lean proof uses no finite packing cutoff or SAT certificate.

Section 13 also has a [direct Lean check of the five-for-four exchange](https://github.com/Javilop/erdos-719-cubic-reduction/blob/a3ad80d631d23c339ff805259d671dce561f860c/formal/README.md) and a [public kernel replay](https://github.com/Javilop/erdos-719-cubic-reduction/actions/runs/51202041143). Given the crossing data and the ownership conditions, `Crossing.Arrow.geometry` proves the ten intersection bounds and `Crossing.Arrow.twoCycles` constructs the larger packing. The argument producing these data is written in the paper. The separate formal proof of Theorem 1 above avoids that step.

The [Lean guide](LEAN.md) describes the proof, the precise restriction of the official statement and the commands to check the build, axioms, twelve negative controls and fresh kernel replay. The article follows its original argument via the size-21 result cited above. Its local Python tests can be run separately.

```sh
python3 -B checks/verify.py
```

The [verification guide](VERIFICATION-GUIDE-5deb3r.md) compares the Lean statement with Theorem 1 clause by clause and records two independent reproductions.

All files other than the manifest are recorded in [SHA256SUMS](SHA256SUMS).

## Credits and licensing

Javi Lopez directed the investigation with extensive assistance from OpenAI Codex (GPT-6) for mathematics, searches, programming, Lean formalization, tests and preparation and revision of the text. See [sources](THIRD-PARTY-NOTICES.md), [citation](CITATION.cff), [MIT for code](LICENSE) and [CC BY 4.0 for text and data](LICENSE-DATA).
