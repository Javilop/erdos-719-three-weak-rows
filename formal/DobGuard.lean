import DobPointing

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Rigidity
open Sauer.Exchanges Sauer.Exchanges.Triples
variable {α : Type*} [DecidableEq α]
variable {F M J K C D G L N R X Y Z : Family α}
variable {U V W H S A B T P Q E I O D' Z' A' B' V' W' L' Y' : Finset α}
variable {a b d e f h i j x y z u v t w p q r s c o a' b' d' y' : α}
variable {l k n : ℕ} {tip : Finset α → α}

structure Guards (a b c d i j : α) : Prop where
  left : i = c → j ≠ a
  right : i = d → j ≠ b
  both : j = a ∨ j = b ∨ i = c ∧ i = d

def Mapped (a b c d i j : α) : Prop :=
  (i = a ∧ j = c) ∨ (i = b ∧ j = d) ∨ (i ≠ a ∧ i ≠ b ∧ Guards a b c d i j)

omit [DecidableEq α] in
theorem Mapped.compatible (s : ¬(c = b ∧ d = a))
    (p : Mapped a b c d i j) (q : Mapped a b c d j i) (f : i ≠ j) : False := by
  unfold Mapped at p q
  rcases p with ⟨_,_⟩|⟨_,_⟩|⟨_,_,⟨_,_,_⟩⟩ <;>
    rcases q with ⟨_,_⟩|⟨_,_⟩|⟨_,_,⟨_,_,_⟩⟩ <;> grind

theorem mark_full (m : Data R G) (v : V ∈ R) (k : FullRow R G V) :
    marks R G V = V := eq_of_subset_of_card_le mark_sub (by rw [m.size v];exact le_of_eq (Eq.symm k))

theorem guards_pick (q : T.card = 4) (x : a ∈ T) (y : b ∈ T) (w : a ≠ b)
    (u : i ≠ a) (v : i ≠ b) (c d : α) :
    ∃ j ∈ T, j ≠ i ∧ Guards a b c d i j := by
  by_cases f : i = c
  · by_cases s : i = d
    · obtain ⟨j,k,l⟩ : ∃ j ∈ T, j ∉ ({i,a,b} : Finset α) := by
        by_contra! h
        have m := card_le_card (show T ⊆ {i,a,b} from fun _ t => h _ t)
        have := card_insert_le i ({a,b} : Finset α)
        rw [card_pair w] at this
        omega
      simp only [mem_insert,mem_singleton,not_or] at l
      exact ⟨j,k,l.1,fun _ => l.2.1,fun _ => l.2.2,.inr (.inr ⟨f,s⟩)⟩
    exact ⟨b,y,v.symm,fun _ => w.symm,fun h => (s h).elim,.inr (.inl rfl)⟩
  exact ⟨a,x,u.symm,fun h => (f h).elim,fun _ => w,.inl rfl⟩

end Sauer.Rigidity
