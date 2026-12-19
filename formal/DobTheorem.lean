import DobPaper

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Rigidity
open Sauer.Exchanges Sauer.Exchanges.Triples
variable {α : Type*} [DecidableEq α]
variable {F M J K C D G L N R X Y Z : Family α}
variable {U V W H S A B T P Q E I O D' Z' A' B' V' W' L' Y' : Finset α}
variable {a b d e f h i j x y z u v t w p q r s c o g a' b' d' y' : α}
variable {l k n : ℕ} {tip : Finset α → α}

/-- Theorem 1 of Three weak rows, in the notation of the statement.
    The input is any family of four-sets and any one of its largest packings. -/
theorem three_weak_rows (u : ∀ T ∈ F, T.card = 4) (m : Largest F M) :
    ∃ C : Family α, (∀ S ∈ C, S.card = 3) ∧ (∀ T ∈ F, ∃ S ∈ C, S ⊆ T) ∧
      C.card ≤ 3 * M.card + ((weakRows F M).card - 3) := by
  obtain ⟨C,c,h,q⟩ := (rigidity_double u m).1
  exact ⟨C,c,h,by split at q <;> omega⟩

/-- Strengthening when a weak row exists, sharp already at one weak row. -/
theorem with_weak_row (u : ∀ T ∈ F, T.card = 4) (m : Largest F M)
    (b : (weakRows F M).Nonempty) :
    ∃ C : Family α, (∀ S ∈ C, S.card = 3) ∧ (∀ T ∈ F, ∃ S ∈ C, S ⊆ T) ∧
      C.card + 3 ≤ 3 * M.card + (weakRows F M).card := by
  have a : Data M F := ⟨(largest_iff u).mp m,u⟩
  rw [a.literal] at b ⊢
  exact a.weak_double b

end Sauer.Rigidity
