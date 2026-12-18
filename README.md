# Three weak rows in triple covers

[Article](paper.pdf) · [LaTeX](paper.tex) · [Local checks](checks/README.md) · [GitHub Actions](https://github.com/Javilop/erdos-719-three-weak-rows/actions/workflows/verify.yml)

For a finite family of four-element sets, take a maximum packing $M$ with no repeated triple. Write $m=|M|$. A member outside $M$ is private to a packed row if that row is the only one with which it shares a triple. Let $p$ count the rows with at most one private member each. The minimum size of a triple cover satisfies

$$\tau\le 3m+\max(0,p-3).$$

Thus three times the packing size suffices when some maximum packing has at most three such rows. The number of points and the packing size are unrestricted. This extends [the two-row result](https://github.com/Javilop/erdos-719-rigidity/blob/a08b8176c17f60a4978d1a7f1ff8f3de2bec83d9/paper.pdf).

## Where the bound comes from

- Sections 3–10 control private replacements through a single face, including a pair of rows whose replacements interfere.
- Sections 11–14 bound the number of incomplete five-point supports. Two disjoint transfer cycles would give five mutually avoiding members in place of four.
- Sections 15–18 use the three weak rows together to remove a full support or bound the entire packing by 21 in a minimal obstruction. The [small packing theorem](https://github.com/Javilop/erdos-719-twenty-one/blob/d1c9acaa57a057d07856ca05bff1587b2617641f/paper.pdf) rules this out.
- Section 19 gives the resulting sufficient condition for [Erdős Problem 719](https://www.erdosproblems.com/719) in rank three. This is a partial result. The hypothesis on $p$ is essential to the scope of the deduction.

## Verification

The new proof is written. [The selection lemma in Lean](https://github.com/Javilop/erdos-719-single-replacements/blob/b705824bd5c0db395b4b46728a6eb608235197f3/formal/OneSelection.lean) and [the finite proof for 21](https://github.com/Javilop/erdos-719-twenty-one/tree/d1c9acaa57a057d07856ca05bff1587b2617641f) are separate dependencies. The latter uses computer-assisted checks, including [a certificate replay](https://github.com/Javilop/erdos-719-twenty-one/actions/runs/50283238017). This repository tests local steps by direct set operations. Its workflow does not formally prove Theorem 1 or rerun those dependencies.

```sh
python3 -B checks/verify.py
```

All files other than the manifest are recorded in [SHA256SUMS](SHA256SUMS).

## Credits and licensing

Javi Lopez directed the investigation with extensive assistance from OpenAI Codex for mathematics, searches, programming, tests and preparation and revision of the text. See [sources](THIRD-PARTY-NOTICES.md), [citation](CITATION.cff), [MIT for code](LICENSE) and [CC BY 4.0 for text and data](LICENSE-DATA).
