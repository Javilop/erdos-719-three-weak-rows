import DobDock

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

theorem Forked.dock (p : Forked R G tip V W A B d g b c e f) (i : x ∈ A ∩ B) :
    Dock (A ∩ B) V d g b e f x := by
  refine ⟨p.cp.core.le,?_,fun _ j => disjoint_left.mp p.shy j,(mem_erase.mp p.view.bu).2,
    p.left.left.old,(mem_erase.mp p.view.bu).1,p.left.left.add,p.left.right.add,
    fun j => disjoint_left.mp p.off j ((p.showW _).mpr (.inr (.inr (.inr rfl)))),p.left.diff,i⟩
  rw [card_erase_of_mem (mem_erase.mpr ⟨p.dg,p.left.left.old⟩),
    p.shelf.toData.short p.left.row ((p.showV _).mpr (.inr (.inl rfl)))]

theorem Forked.stop_four (p : Forked R G tip V W A B d g b c e f) : False := by
  obtain ⟨x,i,r⟩ := p.extends_row
  have j := p.dock i
  have t := p.force
  have m := p.shelf.toData
  let L := (others R A B).erase V
  have y : L ⊆ others R A B := erase_subset _ _
  have s : L ⊆ R := fun _ h => (other.mp (y h)).1
  have u : R.card ≤ L.card + 3 := by
    have h := card_sdiff_add_card_inter R ({A,B} : Family α)
    have f : (R ∩ ({A,B} : Family α)).card ≤ 2 :=
      (card_le_card inter_subset_right).trans card_le_two
    have k : L.card ≤ (R \ {A,B}).card := card_le_card y
    have v : (R \ {A,B}).card ≤ L.card + 1 := by
      change (others R A B).card ≤ ((others R A B).erase V).card + 1
      by_cases b : V ∈ others R A B
      · rw [card_erase_of_mem b];omega
      rw [erase_eq_of_notMem b];omega
    omega
  have h : B ∉ L := fun i => (other.mp (y i)).2.2 rfl
  have v : V ∉ L := notMem_erase V _
  have z : Isolated L (insert x (V.erase g)) :=
    ⟨fun _ a g => (mem_erase.mp a).1 (p.extra_only r (s a) (other.mp (y a)).2.1 g)⟩
  have t0 := m.uniform _ t.1
  have r0 := m.uniform _ r.1
  have q0 := m.uniform _ p.spare.mem
  exact m.replace_four s u t.1 r.1 p.spare.mem p.left.right.pr.mem
    (t.2.reduce y) z (PrivateDiscard s h p.spare) (PrivateDiscard s v p.left.right.pr)
    (j.sep01 t0) (j.sep02 t0) (j.sep03 t0)
    (j.sep12 r0) (j.sep13 r0) (j.sep23 q0)

theorem Couple.no_corner (p : Couple R G tip V W d g b c e f)
    (q : CornerPair (remains R {V,W}) (backroom G {V,W}) tip A B) : False := by
  rcases p.less q.left q.right (p.shelf.dual q.left q.small) (p.shelf.dual q.right q.other)
    q.distinct with ⟨a,b⟩|⟨b,a⟩
  · exact Forked.stop_four ⟨p,q,a,b⟩
  have z : CornerPair (remains R {V,W}) (backroom G {V,W}) tip B A :=
    ⟨q.toPeers.flip,by rw [inter_comm];exact q.second,by rw [inter_comm];exact q.first,
      by rw [inter_comm];exact q.core,by rw [inter_comm];exact q.wb,by rw [inter_comm];exact q.va,
      q.both.symm⟩
  exact Forked.stop_four ⟨p,z,b,a⟩

theorem Couple.all (p : Couple R G tip V W d g b c e f) :
    AllTops (remains R {V,W}) (backroom G {V,W}) tip := by
  intro T t
  by_contra! h
  obtain ⟨_,_,u,_⟩ := p.orderly.pair ⟨t,h⟩ p.shelf.remove
  exact p.no_corner u

end Sauer.Rigidity
