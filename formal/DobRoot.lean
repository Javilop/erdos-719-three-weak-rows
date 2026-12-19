import RigPaper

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

/-- The deletion to use for the weak row. -/
def Selected (M F : Family α) (U : Finset α) (d : α) : Prop :=
  d ∈ U ∧ ∀ i ∈ marks M F U, i = d

theorem Residue.selected (a : Residue M F U R G) : ∃ d, Selected M F U d := by
  by_cases b : (marks M F U).Nonempty
  · obtain ⟨d,k⟩ := b
    exact ⟨d,mark_sub k,fun _ j => card_le_one.mp a.low _ j _ k⟩
  obtain ⟨d,i⟩ := a.toData.pos a.row
  exact ⟨d,i,fun _ j => (b ⟨_,j⟩).elim⟩

/-- A demand has at least one recipient in the remaining packing. -/
theorem Residue.demand (a : Residue M F U R G) (s : Selected M F U d)
    (t : T ∈ F) (e : T ∉ G) (n : ¬ U.erase d ⊆ T) :
    ∃ i x, Owner U T i x ∧ i ≠ d ∧ ∃ V ∈ R, Touch V T := by
  have g : Touch U T := Classical.byContradiction fun z => e (a.keep.mpr ⟨t,z⟩)
  have f : T ≠ U := by intro h;subst T;exact n (erase_subset _ _)
  obtain ⟨i,x,o⟩ := a.toData.outside a.row t (a.stuck t g f) g
  have r : i ≠ d := by intro h;subst i;apply n;rw [o.eq];exact subset_insert _ _
  have l : ¬Private M F U T :=
    fun p => r (s.2 _ (marked.mpr ⟨o.hole,_,p,o.not_hole⟩))
  exact ⟨i,x,o,r,a.another t g f l⟩

theorem Residue.invoice (a : Residue M F U R G) (s : Selected M F U d)
    (c : Uniform 3 C) (k : C.card ≤ 3 * R.card) (g : Covers G C)
    (p : ∀ T ∈ F, ∀ i x, Owner U T i x → i ≠ d → (∃ V ∈ R, Touch V T) → Pays C T) :
    Saves M F 2 := by
  refine ⟨insert (U.erase d) C,?_,?_,?_⟩
  · intro S j
    rcases mem_insert.mp j with rfl|e
    · exact a.toData.short a.row s.1
    exact c _ e
  · intro T j
    by_cases v : T ∈ G
    · exact Pays.mono (g _ v) (subset_insert _ _)
    by_cases n : U.erase d ⊆ T
    · exact ⟨_,mem_insert_self _ _,n⟩
    obtain ⟨i,x,o,e,t⟩ := a.demand s j v n
    exact (p _ j _ _ o e t).mono (subset_insert _ _)
  have := card_insert_le (U.erase d) C
  rw [a.size]
  omega

end Sauer.Rigidity
