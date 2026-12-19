import DobDockCover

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

theorem Shortfall.old (p : Shortfall M F U R G tip V W d g b c e f) :
    d ∈ U := by
  by_contra v
  obtain ⟨j,l,n⟩ : ∃ j ∈ U ∩ W, j ∉ V := by
    by_contra! h
    have a : U ∩ W ⊆ {g} := by
      intro i k
      obtain ⟨u,w⟩ := mem_inter.mp k
      have t : i ∈ V ∩ W := mem_inter.mpr ⟨h i k,w⟩
      rw [p.core,mem_insert] at t
      exact t.resolve_left (fun x => v (x ▸ u))
    have s := card_le_card a
    rw [card_singleton,p.flip.meetV] at s
    omega
  have y : j ∈ W \ V := mem_sdiff.mpr ⟨(mem_inter.mp l).2,n⟩
  rw [p.view.gain,mem_insert,mem_singleton] at y
  have t : insert j (V.erase d) ∈ G :=
    y.elim (fun h => h.symm ▸ p.left.left.pr.mem) (fun h => h.symm ▸ p.left.right.pr.mem)
  refine (p.rem.keep.mp t).2 (touching_face ((p.rem.toData.size p.rem.row).trans
    (p.shelf.toData.uniform _ t).symm) (C := insert j (U ∩ V)) ?_ ?_ ?_)
  · rw [card_insert_of_notMem (fun x => n (mem_inter.mp x).2),p.meetV,p.rem.toData.size p.rem.row]
  · exact insert_subset (mem_inter.mp l).1 inter_subset_left
  · apply insert_subset (mem_insert_self _ _)
    intro k s
    obtain ⟨u,r⟩ := mem_inter.mp s
    exact mem_insert_of_mem (mem_erase.mpr ⟨fun h => v (h ▸ u),r⟩)

theorem Shortfall.pinned (p : Shortfall M F U R G tip V W d g b c e f) :
    d ∈ marks M F U := p.fixed p.old p.left.left.old p.right.left.old

theorem Shortfall.other (p : Shortfall M F U R G tip V W d g b c e f) :
    ∃ j ∈ U ∩ W, j ≠ d ∧ j ∉ marks M F U := by
  obtain ⟨j,i,n,_⟩ := twin p.flip.meetV (mem_inter.mpr ⟨p.old,p.right.left.old⟩)
  exact ⟨j,i,n,fun h => n (card_le_one.mp p.rem.low _ h _ p.pinned)⟩

theorem Shortfall.fresh (p : Shortfall M F U R G tip V W d g b c e f) :
    ∃ s ∉ U, Leaf R G V d s := by
  by_cases k : e ∈ U
  · refine ⟨f,?_,p.left.right⟩
    intro w
    have t : ({d,e,f} : Finset α) ⊆ U ∩ W :=
      subset_inter (insert_subset p.old (insert_subset k (singleton_subset_iff.mpr w)))
        (square_tips p.left.left p.view.sq p.view.bu p.view.cu)
    have z := card_le_card t
    rw [three_tips p.left.left p.left.right p.left.diff,p.flip.meetV] at z
    omega
  exact ⟨e,k,p.left.left⟩

end Sauer.Rigidity
