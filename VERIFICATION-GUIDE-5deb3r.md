# Three weak rows: auditing the Lean statement of Theorem 1

Repository `Javilop/erdos-719-three-weak-rows`. EPAD row [5deb3r](https://erdosproblemaday.com/submission/5deb3r), UNVERIFIED since 19 December 2026.

This guide is for a reviewer who has to decide whether the Lean development settles the step that the 19 December review left unevaluated. It compares the statement with the paper clause by clause, states what the formal proof depends on, and records two independent reproductions.

## 1. What the review left unevaluated

The 19 December review checked the Section 2 reduction and reran the Python tests. It did not check:

- Sections 3–18, including the minimal-counterexample bound m ≤ 21;
- the three inputs those sections use: the case p ≤ 2 (877dnt), the Lean selection lemma (m5gbkn, PARTIAL) and the finite cases through ν ≤ 21 (u3qaa6, PARTIAL).

The review says "There is no Lean in this row." It was written against commit f9892ff (18 December). The Lean proof was pushed at commit `213b424` on 19 December at 10:19 UTC. Public CI run [50475469916](https://github.com/Javilop/erdos-719-three-weak-rows/actions/runs/50475469916) passed on that commit. The review page has not been updated since.

The formal proof takes **a different route**. It never uses the cutoff at 21 or the finite cases of u3qaa6. It does not assume the selection lemma of m5gbkn as a hypothesis: every exchange or selection lemma it needs is proved inside the same 184-module build (see §3). So the gap does not need a human reading of Sections 3–18. It needs a check that the Lean statement is Theorem 1. The rest of this guide does that check. EPAD applied the same standard on 25 December when it raised #461 (73w2h8), x6azcr and #811 (zchxfg) to VERIFIED.

Revisions used here:

| Item | Value |
|---|---|
| Lean proof first published | `213b424413b0feffcd26a0f8e3a5d5d7f15fc898` (19 Dec 2026, 10:19 UTC) |
| Current head | `b598c3bee6be85d315e59559737abf5ef9f130e0` (22 Dec). Relative to `213b424` it changes only `README.md` (one link) and `SHA256SUMS`. The Lean files are identical. |
| Paper | `paper.tex` and `paper.pdf` are identical at f9892ff, 213b424 and b598c3b |
| Toolchain | Lean 4.33.1, Mathlib `0df444a360ea` (pinned in `formal/lake-manifest.json`) |
| Public CI | [51202993379](https://github.com/Javilop/erdos-719-three-weak-rows/actions/runs/51202993379) at b598c3b. Both jobs green. |

## 2. Paper statement and Lean statement, side by side

**Paper, Section 1 (unchanged since f9892ff).** Let F be a finite family of distinct four-sets. Members touch if they share a triple, equality included. τ is the minimum number of triples covering all members by inclusion. Let M be a maximum packing, m = |M|. A member outside M with just one owner (one row of M it touches) is *private* to that row. A row is weak if it has at most one private member. p is the number of weak rows.

> **Theorem 1.** For every such packing, τ ≤ 3m + max{0, p − 3}.

**Lean, `formal/DobTheorem.lean`, lines 16–18:**

```lean
theorem three_weak_rows (u : ∀ T ∈ F, T.card = 4) (m : Largest F M) :
    ∃ C : Family α, (∀ S ∈ C, S.card = 3) ∧ (∀ T ∈ F, ∃ S ∈ C, S ⊆ T) ∧
      C.card ≤ 3 * M.card + ((weakRows F M).card - 3)
```

Here `Family α := Finset (Finset α)` (`Packing.lean:48`) and `α` is any type with decidable equality. The definitions are in `formal/RigLiteral.lean`:

```lean
def Shares (U W : Finset α) : Prop := ∃ S : Finset α, S.card = 3 ∧ S ⊆ U ∧ S ⊆ W
def FacePacking (M : Family α) : Prop := ∀ U ∈ M, ∀ W ∈ M, U ≠ W → ¬Shares U W
def Largest (F M : Family α) : Prop :=
  M ⊆ F ∧ FacePacking M ∧ ∀ N ⊆ F, FacePacking N → N.card ≤ M.card
def replacements (F M : Family α) (U : Finset α) : Family α :=
  F.filter fun T => T ∉ M ∧ Shares U T ∧ ∀ W ∈ M, Shares W T → W = U
def weakRows (F M : Family α) := M.filter fun U => (replacements F M U).card ≤ 1
```

Clause by clause:

| Paper | Lean | Check |
|---|---|---|
| Finite family of distinct four-sets | `F : Finset (Finset α)` with `u : ∀ T ∈ F, T.card = 4` | A `Finset` has no repeated members. The type of points is arbitrary, so this is at least as general as the paper. |
| Touch = share a triple, equality included | `Shares U W` asks for a 3-set inside U ∩ W | Equivalent to \|U ∩ W\| ≥ 3. For U = W of size 4 it holds, matching "including equality". `shares_iff` proves Shares ⇔ the internal `Touch` for four-sets. |
| Packing = pairwise avoiding members | `FacePacking M` constrains distinct pairs only | Same. |
| M a maximum packing | `Largest F M`: M ⊆ F, a packing, and no packing N ⊆ F is larger | Same. `largest_iff` links it to the internal predicate. |
| Private to U: outside M, its only owner is U | `T ∈ F`, `T ∉ M`, `Shares U T` and every `W ∈ M` with `Shares W T` equals U | Same. "Just one owner" means exactly one, and the conjunction says exactly that. |
| Weak: at most one private member | `(replacements F M U).card ≤ 1` | Same. |
| p | `(weakRows F M).card` | Same. |
| τ ≤ bound | There is a set C of 3-sets, each member of F containing one of them, with \|C\| ≤ bound | τ is the least such \|C\|, so this is τ ≤ bound. |
| max{0, p − 3} | `(weakRows F M).card - 3` on ℕ | Natural subtraction truncates at 0, so it equals max{0, p − 3}. |
| "For every such packing" | M is a free variable. The only hypothesis on it is `Largest F M`. | Universal over all maximum packings, as in the paper. |

There are no other hypotheses. The equivalences `shares_iff`, `largest_iff`, `Data.replacements` and `Data.literal` show that the statement means what it says and is not an artefact of internal predicates. Each of them has its own axiom report.

### Other statements in the same development

- `with_weak_row` (`DobTheorem.lean:23`). If p ≥ 1, some cover has |C| + 3 ≤ 3m + p. This is sharper than Theorem 1. One weak row already saves two triples.
- `rigidity_double` (`DobPaper.lean:45`). It gives the bound and the equality case for p ≤ 2: an optimal cost of 3m holds exactly for unions of m complete five-point blocks (`BlockFamily`). That is the content of the cited input 877dnt, now proved inside this development.
- `cover_at_most_three` (`DobPaper.lean:53`). If p ≤ 3, then τ ≤ 3m.
- `erdos_719_three_weak` (`DobPaper.lean:62`) and `erdos_719_three_restricted` (`DobBridge.lean:8`). This is Section 19. The second states the Formal Conjectures #719 conclusion with exactly two hypotheses inserted: r = 3, and some largest packing of the tetrahedra has at most three weak rows. `ci/upstream.py` compares five upstream definitions verbatim and checks that the statement is the upstream one with only those two hypotheses inserted. The upstream source is google-deepmind/formal-conjectures at 7f9b65c, checked against SHA-256 digests.

## 3. The proof depends on nothing outside the repository

- **Import closure.** The 184 files of `formal/` import only each other and 17 Mathlib modules (listed in `MathlibModules.txt`). No other project, data file or certificate is imported.
- **Source check (ours).** A grep over all 184 files finds no `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `skipKernelTC` or `axiom` declaration. `decide` appears in 33 files. It is the kernel-checked tactic, not `native_decide`, and the fresh replay re-checks it.
- **No external finite input.** There is no packing cutoff, SAT certificate or table from u3qaa6. The exchange and selection library the proof uses (the `One*`, `Or*` and `Exchange*` files) is proved in the same build. It is not imported from m5gbkn or assumed. The route is outlined in `LEAN.md`, "An alternative proof". It deletes the neighbourhoods of all but one weak row. The rest is the single-weak-row saving `Data.singleton_double`, the residue analysis `Residue.rich_double`, and the book/pair cases (`DobPlanSolo`, `DobDockCover`, `DobDockApart`).

## 4. Public CI (audited, not rerun by EPAD)

Run [51202993379](https://github.com/Javilop/erdos-719-three-weak-rows/actions/runs/51202993379), head b598c3b, conclusion `success`. Job "Triple covers, equality, decomposition and kernel replay", 23:57–00:03 UTC. In the log:

- `sha256sum --check SHA256SUMS` passes on every file;
- the upstream comparison prints "Five definitions and the restricted #719 conclusion match Formal Conjectures at 7f9b65c…";
- `lake build --wfail` builds every module;
- `Audit.lean` prints 756 axiom reports. `upstream.py --axioms` requires exactly that set and only `propext`, `Classical.choice`, `Quot.sound`;
- twelve unchanged signatures are accepted. Twelve targeted edits are rejected, each with a type mismatch at lines 15, 20, 25, 30, 35, 40, 46, 52, 57, 62, 69 and 77. These include the offset in the cardinal bound (`- 3` → `- 4`), the number of weak rows (`≤ 3` → `≤ 4`) in `cover_at_most_three`, and the range of the official corollary;
- `leanchecker --fresh Audit` replays the kernel.

Run 50475469916 at 213b424, 19 December, also passed.

## 5. Independent local reproduction (25 December 2026)

On macOS arm64 we used Lean 4.33.1 and a locally built Mathlib at exactly `0df444a360ea`. Batteries, Aesop, Qq and the other dependencies were also at the revisions in `formal/lake-manifest.json`. Our own build script (not Lake) compiled the modules from the checked-out sources at b598c3b.

| Check | Result |
|---|---|
| `shasum -a 256 -c SHA256SUMS` | all OK |
| 184 modules compiled with `-DwarningAsError=true -M4096 -j1` | 184 built, 0 failures |
| Axiom reports from `Audit.lean` | 756 reports, all within `propext`, `Classical.choice`, `Quot.sound`. `ci/upstream.py --axioms` prints "756 reports checked. Only standard axioms." |
| `ci/upstream.py --upstream` | "Five definitions and the restricted #719 conclusion match Formal Conjectures at 7f9b65c…" |
| `ci/positive.lean.in` | accepted with empty output |
| `ci/negative.lean.in` | rejected with exit code 1, errors at lines 15, 20, 25, 30, 35, 40, 46, 52, 57, 62, 69, 77. Lines 57 and 62 report "Application type mismatch" and the rest "Type mismatch", the same as in CI. |
| `leanchecker --fresh -v Audit` | exit code 0 ("replaying Audit with --fresh") |

`three_weak_rows`, `with_weak_row`, `rigidity_double`, `cover_at_most_three`, `erdos_719_three_weak`, `erdos_719_three_restricted`, `shares_iff`, `largest_iff`, `Data.replacements` and `Data.literal` all report exactly `propext, Classical.choice, Quot.sound`.

## 6. A numerical check of the statement

As a guard against a misread definition, we transcribed `Shares`, `FacePacking`, `Largest`, `replacements` and `weakRows` literally into Python. We then tested random families of four-sets on 5–8 points. The families were biased towards overlapping five-point blocks, the extremal configurations. For each family the script enumerates **every** maximum packing, computes τ exactly by branch and bound, and checks both Theorem 1 and the sharper `with_weak_row`.

| Batch | Families | (family, maximum packing) pairs | Violations | Theorem 1 tight | `with_weak_row` tight |
|---|---:|---:|---:|---:|---:|
| seed 3 | 400 | 2,455 | 0 | 415 | 101 |
| seed 17 | 3,000 | 19,796 | 0 | 2,675 | 814 |

The sharp cases include one row with no private member (τ = 1 = 3·1 + 1 − 3) and the complete five-point block (τ = 3 = 3m with p = 0). These are the two extremes in `rigidity_double`. The tests show that the definitions are coherent and the bound is tight. They are not part of the proof.

## 7. Scope and what remains

- The paper's own route (Sections 3–18, through the size-21 theorem) remains unrefereed. Theorem 1 no longer depends on it.
- Theorem 1 is a sufficient condition. The rank-three consequence is restricted to triple systems whose tetrahedra admit a largest packing with at most three weak rows. The general #719 conjecture stays open.
- The Python tests of `checks/` are independent of the formal proof and are not needed by it.

---

Prepared on 25 December 2026 with assistance from Anthropic's Claude.
