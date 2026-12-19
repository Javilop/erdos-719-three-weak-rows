import DobFlatSave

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

theorem Flat.column (p : Flat R G tip U V W E A B h)
    (g : Residue M F U R G) (y : ¬ Saves M F 2) (u : b ∈ B) :
    ∃ a ∈ A, Corner G (others R V W) E a b := by
  by_contra! e
  have t : (B.erase b).card = 1 := by rw [card_erase_of_mem u,p.bsize]
  obtain ⟨b',j⟩ := card_eq_one.mp t
  have r : b' ∈ B.erase b := j.symm ▸ mem_singleton_self _
  have f : (insert b' E).card = 3 := by
    rw [card_insert_of_notMem (disjoint_left.mp p.eb.symm (mem_erase.mp r).2),p.es]
  have x := p.ordinary (Subset.refl E)
  have w := p.flip.ordinary (Subset.refl E)
  have k : E.Nonempty := card_pos.mp (by rw [p.es];decide)
  obtain ⟨d,s⟩ := g.selected
  let X := insert (insert b' E) (strips A E ∪ strips B E)
  have l : strips A E ⊆ X := subset_union_left.trans (subset_insert _ _)
  have m : strips B E ⊆ X := subset_union_right.trans (subset_insert _ _)
  refine y (p.save g s (X := X) ?_ ?_ ((p.some (Subset.refl E) k).mono l)
    ((p.flip.some (Subset.refl E) k).mono m) ?_
    (fun _ _ _ _ i _ => l (mem_image_of_mem _ i)) (fun _ _ _ _ i _ => m (mem_image_of_mem _ i)))
  · intro S i
    rcases mem_insert.mp i with rfl|a
    · exact f
    exact (mem_union.mp a).elim (x.1 _) (w.1 _)
  · have := card_union_le (strips A E) (strips B E)
    exact (card_insert_le _ _).trans (by have := x.2;have := w.2;have := p.es;omega)
  intro a k c m' q
  have z : c ∈ B.erase b := mem_erase.mpr ⟨fun n => e a k (n ▸ q),m'⟩
  have o : c = b' := mem_singleton.mp (j ▸ z)
  subst c
  exact ⟨_,mem_insert_self _ _,subset_insert _ _⟩

theorem Flat.force (p : Flat R G tip U V W E A B h)
    (g : Residue M F U R G) (y : ¬ Saves M F 2)
    (s : Selected M F U d) (k : x ∈ E) :
    ∃ i ∈ B, i ≠ d ∧ Ask F (others R V W) U i x := by
  by_contra! e
  let S := E.erase x
  have r : S.card = 1 := by unfold S;rw [card_erase_of_mem k,p.es]
  have u := p.ordinary (erase_subset x E)
  have w := p.flip.ordinary (Subset.refl E)
  have k₁ : E.Nonempty := card_pos.mp (by rw [p.es];decide)
  have k₂ : S.Nonempty := card_pos.mp (by rw [r];decide)
  let X := (strips A S ∪ strips B E) ∪ strips E A
  have l : strips A S ⊆ X := subset_union_left.trans subset_union_left
  have m : strips B E ⊆ X := subset_union_right.trans subset_union_left
  have n : strips E A ⊆ X := subset_union_right
  refine y (p.save g s (X := X) ?_ ?_ ((p.some (erase_subset x E) k₂).mono l)
    ((p.flip.some (Subset.refl E) k₁).mono m) ?_ ?_
    (fun _ _ _ _ i _ => m (mem_image_of_mem _ i)))
  · intro Z j
    rcases mem_union.mp j with q|a
    · exact (mem_union.mp q).elim (u.1 _) (w.1 _)
    exact p.prescribe.1 _ a
  · have := card_union_le (strips A S) (strips B E)
    have := u.2
    have := w.2
    have := p.es
    have := p.prescribe.2.2
    exact (card_union_le _ _).trans (by unfold S at *;omega)
  · intro a i b _ _
    exact ⟨_,n (mem_image_of_mem _ i),
      insert_subset (mem_insert_self _ _) ((subset_insert b E).trans (subset_insert _ _))⟩
  intro i j f z a q
  exact l (mem_image_of_mem _ (mem_erase.mpr ⟨fun b => e _ j f (b ▸ q),a⟩))

end Sauer.Rigidity
