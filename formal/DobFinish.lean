import DobDockApart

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

/-- In a residue with no further weak row one saves two faces.
    The top, one-book, and paired-book alternatives are exhaustive. -/
theorem Residue.rich_double (a : Residue M F U R G) (r : Rich R G) : Saves M F 2 := by
  by_cases n : Saves R G 3
  · exact a.tail3 n
  by_cases h : ∀ V ∈ R, 2 ≤ (marks R G V).card
  · obtain ⟨x,_⟩ := a.toData.pos a.row
    let : Inhabited α := ⟨x⟩
    choose! tip z using fun V (j : V ∈ R) =>
      top_exists a.smaller.maximum a.smaller.uniform j (h V j)
    exact a.top_double (tip := tip) ⟨a.smaller,h,z⟩
  push Not at h
  obtain ⟨V,i,t⟩ := h
  obtain ⟨d,e,f,l,m,k⟩ := leaves a.smaller.maximum a.smaller.uniform i (by omega) (r _ i)
  have p : Spine R G V d e f := ⟨i,l,m,k⟩
  have y : Pressed R G := ⟨a.smaller,r,n⟩
  rcases y.books p with ⟨tip,s⟩|⟨W,g,b,c,tip,o,s⟩
  · exact Fixed.solo_done (C := {V.erase d}) (tip := tip) (V := V) ⟨s.solo p,n⟩ a
  by_contra v
  exact Shortfall.stuck (show Shortfall M F U R G tip V W d g b c e f from
    ⟨⟨o,s,n⟩,a,v⟩)

theorem Data.singleton_double (m : Data M F) (e : poor M F = {U}) : Saves M F 2 :=
  (m.residue e).rich_double (rich_remainder e)

/-- Deleting all but one weak neighbourhood costs at most four
faces per row. The last weak neighbourhood saves two. -/
theorem Data.weak_double (m : Data M F) (b : (poor M F).Nonempty) :
    ∃ C : Family α, Uniform 3 C ∧ Covers F C ∧ C.card + 3 ≤ 3 * M.card + (poor M F).card := by
  obtain ⟨U,i⟩ := b
  let D := (poor M F).erase U
  have e : D ⊆ M := (erase_subset _ _).trans poor_sub
  obtain ⟨C,c,h,s⟩ := (m.peel e).singleton_double (keep_one i)
  obtain ⟨X,x,q,t⟩ := m.pay_deleted e
  refine ⟨C ∪ X,fun _ j => (mem_union.mp j).elim (c _) (x _),?_,?_⟩
  · intro T j
    by_cases k : T ∈ Rigidity.peel F D
    · exact Pays.mono (h _ k) subset_union_left
    exact (t _ j k).mono subset_union_right
  have := card_union_le C X
  have a : D.card = (poor M F).card - 1 := card_erase_of_mem i
  have y := card_le_card e
  have p := card_pos.mpr (show (poor M F).Nonempty from ⟨_,i⟩)
  rw [card_sdiff_of_subset e] at s
  omega

end Sauer.Rigidity
