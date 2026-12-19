import DobSlice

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

/-- Pricing a single exception in an arbitrary subfamily. -/
theorem Tops.one_ticket (m : Tops R G tip) (z : D ⊆ R)
    (j : V ∈ D) (p : Prescribed V X) (U : Finset α) :
    ∃ C, Uniform 3 C ∧ C.card ≤ 3 * D.card ∧ Inside D G tip C ∧
      X ⊆ C ∧ ∀ L ∈ D, L ≠ V → defaultBill U L ⊆ C := by
  let bill (L : Finset α) := if L = V then X else defaultBill U L
  have pres (L) (i : L ∈ D) : Prescribed (insert (tip L) L) (bill L) := by
    refine Prescribed.up ?_ (subset_insert _ _)
    unfold bill
    split_ifs with h
    · subst L;exact p
    exact wants_two (m.toData.size (z i)) _
  obtain ⟨C,c⟩ := m.tickets z pres
  refine ⟨C,c.unif,c.bound,c.inside,?_,?_⟩
  · simpa [bill] using c.demands _ j
  intro L i n
  simpa [bill,n] using c.demands L i

/-- Two demands at the same tip can substitute in one direction. -/
def Swap (U V W : Finset α) (d x : α) : Prop :=
  (U ∩ W).card = 2 ∧ x ∈ W \ U ∧ U ∩ W ⊆ insert d (U ∩ V)

theorem Slice.outbound (l : Slice U E A a d b) (p : Rect R G tip V W E A B h)
    (g : Residue M F U R G) (s : Selected M F U i)
    (j : S ∈ R) (n : S ≠ V) (x : Swap U V S i b) : Saves M F 2 := by
  obtain ⟨C,c,k,r,f,z⟩ := p.toTops.one_ticket (Subset.refl R) p.left p.prescribe U
  have pay := p.clear r (fun _ m => f (mem_image_of_mem _ m))
  exact g.redirect s j n x.1 x.2.1 x.2.2 c k pay ((l.diagonal p).trans f) z

theorem swap_of_inter (b : (U ∩ W).card = 2) (d : i ∈ U ∩ W) (n : i ∉ U ∩ V)
    (r : x ∈ W \ U) (t : y ∈ U ∩ V) (u : y ∈ U ∩ W) : Swap U V W i x := by
  have a : i ≠ y := fun e => n (e.symm ▸ t)
  have f : ({i,y} : Finset α) = U ∩ W := eq_of_subset_of_card_le
    (insert_subset d (singleton_subset_iff.mpr u)) (by rw [b,card_pair a])
  refine ⟨b,r,?_⟩
  rw [← f]
  exact insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (mem_insert_of_mem t))

theorem wants_short (v : V.card = 4) (q : (U ∩ V).card = 2) (b : x ∈ V \ U) :
    (wants U V (· ≠ x)).card ≤ 1 := by
  have f : ((V \ U).erase x).card = 1 := by
    have := card_sdiff_add_card_inter V U
    rw [inter_comm,q,v] at this
    rw [card_erase_of_mem b];omega
  apply card_le_one.mpr
  intro S i T j
  obtain ⟨_,y,l,r,rfl⟩ := want.mp i
  obtain ⟨_,z,k,o,rfl⟩ := want.mp j
  rw [card_le_one.mp f.le _ (mem_erase.mpr ⟨r,l⟩) _ (mem_erase.mpr ⟨o,k⟩)]

end Sauer.Rigidity
