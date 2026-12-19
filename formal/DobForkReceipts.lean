import DobFork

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

def lot (A B : Finset α) (d b e : α) : Family α :=
  {A.erase b, B.erase e, insert d (A ∩ B)}

theorem lot_le : (lot A B d b e).card ≤ 3 :=
  (card_insert_le _ _).trans (Nat.succ_le_succ card_le_two)

theorem Forked.lot_u (p : Forked R G tip V W A B d g b c e f) :
    Uniform 3 (lot A B d b e) := by
  intro T i
  simp only [lot,mem_insert,mem_singleton] at i
  rcases i with rfl|rfl|rfl
  · exact p.shelf.toData.short (mem_sdiff.mp p.cp.left).1
      ((p.showA _).mpr (.inr (.inl rfl)))
  · exact p.shelf.toData.short (mem_sdiff.mp p.cp.right).1
      ((p.showB _).mpr (.inr (.inl rfl)))
  have j : d ∉ A ∩ B := fun h =>
    disjoint_left.mp p.shy h p.left.left.old
  rw [card_insert_of_notMem j,p.cp.core]

def discountPair (V W A B : Finset α) (d g b c e : α) :=
  catalog V W d b c ∪ {V.erase g,W.erase g} ∪ lot A B d b e

theorem discountPair_le : (discountPair V W A B d g b c e).card ≤ 9 := by
  have t := card_union_le (catalog V W d b c) {V.erase g,W.erase g}
  exact (card_union_le _ _).trans
    (Nat.add_le_add (t.trans (Nat.add_le_add catalog_le card_le_two)) lot_le)

theorem Forked.pair_u (p : Forked R G tip V W A B d g b c e f) :
    Uniform 3 (discountPair V W A B d g b c e) := by
  intro T i
  rcases mem_union.mp i with z|l
  · rcases mem_union.mp z with j|k
    · exact p.toMirror.uniform p.shelf.toData _ j
    rcases mem_insert.mp k with rfl|x
    · exact p.shelf.toData.short p.left.row ((p.showV _).mpr (.inr (.inl rfl)))
    rw [mem_singleton.mp x]
    exact p.shelf.toData.short p.right.row ((p.showW _).mpr (.inr (.inl rfl)))
  exact p.lot_u _ l

theorem Ordinary.buy_three (m : Ordinary R G tip U) (x : U.erase a ∈ C)
    (y : stem R G tip U ∈ C) (z : proposal R G tip U ∈ C) : Honest G tip U C := by
  intro T t u
  rcases m.in_top t u with rfl|⟨d,o⟩
  · exact ⟨_,x,erase_subset _ _⟩
  by_cases k : d ∈ marks R G U
  · exact ⟨_,y,stem_good o k⟩
  exact ⟨_,z,proposed ⟨t,d,k,o⟩⟩

theorem Forked.both (p : Forked R G tip V W A B d g b c e f) :
    Honest G tip A (discountPair V W A B d g b c e) ∧
    Honest G tip B (discountPair V W A B d g b c e) := by
  constructor
  · exact (p.shelf.rest _ p.cp.left).buy_three
      (a := b) (by simp [discountPair,lot]) (by simp [discountPair,lot,p.stemA])
      (by simp [discountPair,p.orderA])
  exact (p.shelf.rest _ p.cp.right).buy_three
    (a := e) (by simp [discountPair,lot]) (by simp [discountPair,lot,p.stemB])
    (by simp [discountPair,p.orderB])

end Sauer.Rigidity
