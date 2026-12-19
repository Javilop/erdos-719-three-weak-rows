import DobRectangle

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

/-- Paying for both marked faces in V suffices outside all tops. -/
theorem Rect.clear (p : Rect R G tip V W E A B h)
    (k : Inside R G tip C) (z : ∀ a ∈ A, insert a E ∈ C) : Covers G C := by
  intro T t
  rcases p.ext _ t with ⟨L,i,l⟩|⟨a,i,b,_,rfl⟩
  · exact k _ i _ t l
  exact ⟨_,z _ i,insert_subset (mem_insert_self _ _) ((subset_insert b E).trans (subset_insert _ _))⟩

def strips (E A : Finset α) : Family α := A.image (fun a => insert a E)

theorem mem_strips : S ∈ strips E A ↔ ∃ a ∈ A, insert a E = S := mem_image

theorem Rect.prescribe (p : Rect R G tip V W E A B h) : Prescribed V (strips E A) := by
  refine ⟨?_,?_,card_image_le.trans p.asize.le⟩
  · intro S i
    obtain ⟨a,j,rfl⟩ := mem_strips.mp i
    rw [card_insert_of_notMem (disjoint_left.mp p.ea.symm j),p.es]
  intro S i
  obtain ⟨a,j,rfl⟩ := mem_strips.mp i
  rw [p.vx]
  exact insert_subset (mem_union_right _ j) subset_union_left

theorem Rect.head (p : Rect R G tip V W E A B h) : E ⊆ V := by
  rw [p.vx];exact subset_union_left

theorem Rect.tail (p : Rect R G tip V W E A B h) : A ⊆ V := by
  rw [p.vx];exact subset_union_right

theorem Rect.default_sub (p : Rect R G tip V W E A B h)
    (e : (U ∩ V).card ≠ 2 ∨ E ⊆ U) : defaultBill U V ⊆ strips E A := by
  intro S j
  obtain ⟨k,w,i,_,rfl⟩ := want.mp j
  have g := e.resolve_left (fun f => f k)
  have f : E = U ∩ V := eq_of_subset_of_card_le (subset_inter g p.head)
    (by rw [p.es,k])
  rw [← f]
  obtain ⟨l,r⟩ := mem_sdiff.mp i
  rw [p.vx,mem_union] at l
  exact mem_strips.mpr ⟨w,l.resolve_left (fun q => r (g q)),rfl⟩

theorem Rect.easy (p : Rect R G tip V W E A B h)
    (a : Residue M F U R G) (e : (U ∩ V).card ≠ 2 ∨ E ⊆ U) : Saves M F 2 := by
  let bill (L : Finset α) := if L = V then strips E A else defaultBill U L
  have pres (L) (j : L ∈ R) : Prescribed (insert (tip L) L) (bill L) := by
    refine Prescribed.up ?_ (subset_insert _ _)
    unfold bill
    split_ifs with h
    · subst L;exact p.prescribe
    exact wants_two (p.toData.size j) _
  obtain ⟨C,c⟩ := p.toTops.tickets (Subset.refl R) pres
  have y : strips E A ⊆ C := by simpa [bill] using c.demands _ p.left
  obtain ⟨d,s⟩ := a.selected
  refine a.covered s c.unif c.bound (p.clear c.inside (fun _ i => y (mem_image_of_mem _ i))) ?_
  intro L j
  by_cases f : L = V
  · subst L;exact (p.default_sub e).trans y
  simpa [bill,f] using c.demands L j

end Sauer.Rigidity
