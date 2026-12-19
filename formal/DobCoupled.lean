import DobMarriage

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

theorem Couple.pair_only (p : Couple R G tip V W d g b c e f)
    (a : Peers (remains R {V,W}) (backroom G {V,W}) tip A B)
    (j : S ∈ remains R {V,W}) (k : Dual (remains R {V,W}) (backroom G {V,W}) S) :
    S = A ∨ S = B :=
  p.limited a.left a.right (p.shelf.dual a.left a.small) (p.shelf.dual a.right a.other)
    a.distinct j (p.shelf.dual j k)

theorem Couple.orderly (p : Couple R G tip V W d g b c e f) :
    Orderly (remains R {V,W}) (backroom G {V,W}) tip := by
  refine ⟨fun _ j k _ => p.bill.plain_tail j k,?_,?_⟩
  · intro U L A a s i
    exact ((p.pair_only a s.right s.other).elim s.distinct.symm i.symm).elim
  intro U L A B a s
  have x := p.pair_only a.toPeers s.left s.small
  have y := p.pair_only a.toPeers s.right s.other
  have n := s.distinct
  grind

/-- Two ordinary senders face a pair of books. The first request
    is at V and the second at W. -/
structure Forked (R G : Family α) (tip : Finset α → α)
    (V W A B : Finset α) (d g b c e f : α) : Prop extends Couple R G tip V W d g b c e f where
  cp : CornerPair (remains R {V,W}) (backroom G {V,W}) tip A B
  orderA : proposal R G tip A = V.erase g
  orderB : proposal R G tip B = W.erase g

theorem Forked.flip (p : Forked R G tip V W A B d g b c e f) :
    Forked R G tip W V B A d g e f b c := by
  have v := p.cp
  refine ⟨p.toCouple.flip,?_,p.orderB,p.orderA⟩
  rw [pair_comm W V]
  exact ⟨v.toPeers.flip,by rw [inter_comm];exact v.second,by rw [inter_comm];exact v.first,
    by rw [inter_comm];exact v.core,by rw [inter_comm];exact v.wb,by rw [inter_comm];exact v.va,
    v.both.symm⟩

theorem Forked.dualA (p : Forked R G tip V W A B d g b c e f) : Dual R G A :=
  p.shelf.dual p.cp.left p.cp.small

theorem Forked.dualB (p : Forked R G tip V W A B d g b c e f) : Dual R G B :=
  p.shelf.dual p.cp.right p.cp.other

theorem Forked.focus (p : Forked R G tip V W A B d g b c e f) : tip A = d := by
  have i : tip A ∈ V.erase g := p.orderA ▸ mem_insert_self _ _
  have j : tip A ∈ W.erase g := by rw [p.cp.eq,← p.orderB];exact mem_insert_self _ _
  obtain ⟨n,k⟩ := mem_erase.mp i
  have q := mem_inter.mpr ⟨k,(mem_erase.mp j).2⟩
  rw [p.core,mem_insert,mem_singleton] at q
  exact q.resolve_right n

theorem Forked.marksA (p : Forked R G tip V W A B d g b c e f) :
    marks R G A = {b,c} := by
  refine eq_of_subset_of_card_le ?_ (by rw [card_pair p.right.diff];exact le_of_eq (Eq.symm p.dualA))
  intro i j
  have h : i ∈ V.erase g := p.orderA ▸ mem_insert_of_mem j
  have v : i ≠ d := by
    intro k
    exact (p.shelf.rest _ p.cp.left).top.out
      ((k.trans p.focus.symm) ▸ mark_sub j)
  obtain ⟨n,t⟩ := mem_erase.mp h
  rw [mem_insert,mem_singleton]
  exact (((p.showV _).mp t).resolve_left v).resolve_left n

end Sauer.Rigidity
