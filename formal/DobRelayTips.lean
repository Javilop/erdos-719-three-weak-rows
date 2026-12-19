import DobRelayEq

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

theorem Slice.fresh (l : Slice U E A a d b) (p : Rect R G tip V W E A B h)
    (g : Residue M F U R G) : h ∉ U := by
  obtain ⟨P,r,o⟩ := (p.toTops.top V p.left).get (show b ∈ marks R G V from p.va.symm ▸ l.last)
  rw [p.vh] at o
  intro t
  refine (g.keep.mp r.mem).2 (touching_face ((g.toData.size g.row).trans (p.uniform _ r.mem).symm)
    (C := insert h (U ∩ V)) ?_ (insert_subset t inter_subset_left) ?_)
  · rw [card_insert_of_notMem (fun i => p.out (mem_inter.mp i).2),l.split p,g.toData.size g.row]
  refine insert_subset o.fresh ?_
  intro i j
  obtain ⟨u,v⟩ := mem_inter.mp j
  exact o.mem.mpr (.inr ⟨fun e => l.new (e ▸ u),v⟩)

theorem Rect.separate (p : Rect R G tip V W E A B h)
    (j : V' ∈ R) (n : Arrow R G tip V V') (r : Arrow R G tip W W') : V' ≠ W' := by
  rintro rfl
  have t : h ∉ A ∪ B := fun i =>
    (mem_union.mp i).elim (fun k => p.out (p.tail k)) (fun k => p.flip.out (p.flip.tail k))
  have s : insert h (A ∪ B) ⊆ V' := insert_subset (p.request n (mem_insert_self _ _))
    (union_subset ((subset_insert _ _).trans (p.request n)) ((subset_insert _ _).trans (p.flip.request r)))
  have l := card_le_card s
  rw [card_insert_of_notMem t,card_union_of_disjoint p.ab,p.asize,p.bsize,p.toData.size j] at l
  omega

theorem Rect.different_pair (p : Rect R G tip V W E A B h)
    (j : V' ∈ R) (n : Arrow R G tip V V') (v : (U ∩ V').card = 2)
    (k : W' ∈ R) (r : Arrow R G tip W W') (z : h ∉ U) :
    U ∩ V' ≠ U ∩ W' := by
  intro f
  have t : (insert h (U ∩ V')).card = 3 := by
    rw [card_insert_of_notMem (fun i => z (mem_inter.mp i).1),v]
  refine p.separate j n r (p.toData.share j k t
    (insert_subset (p.request n (mem_insert_self _ _)) inter_subset_right) ?_)
  rw [f]
  exact insert_subset (p.flip.request r (mem_insert_self _ _)) inter_subset_right

theorem four_pairs (u : U.card = 4) (q : a ∈ U) (t : A ⊆ U) (r : B ⊆ U)
    (y : A.card = 2) (z : B.card = 2) (n : A ≠ B) (v : a ∉ A) (w : a ∉ B) :
    (A ∩ B).Nonempty ∧ A ∪ B = U.erase a := by
  have k : A ∪ B ⊆ U.erase a := by
    intro x j
    refine mem_erase.mpr ⟨?_,union_subset t r j⟩
    rintro rfl
    exact (mem_union.mp j).elim v w
  have s := card_le_card k
  have f := card_union_add_card_inter A B
  rw [card_erase_of_mem q,u] at s
  have e : 2 < (A ∪ B).card := by
    by_contra! h
    exact n ((eq_of_subset_of_card_le subset_union_left (by omega : (A ∪ B).card ≤ A.card)).trans
      (eq_of_subset_of_card_le subset_union_right (by omega : (A ∪ B).card ≤ B.card)).symm)
  exact ⟨card_pos.mp (by omega),eq_of_subset_of_card_le k (by rw [card_erase_of_mem q,u];omega)⟩

end Sauer.Rigidity
