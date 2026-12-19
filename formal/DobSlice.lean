import DobSimple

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

structure Slice (U E A : Finset α) (a d b : α) : Prop where
  core : U ∩ E = {a}
  marked : U ∩ A = {d}
  tail : A = {d,b}
  new : b ∉ U

theorem Rect.slice (p : Rect R G tip V W E A B h)
    (q : (U ∩ V).card = 2) (c : U ∩ E = {a}) :
    ∃ d b, Slice U E A a d b := by
  have g : (U ∩ A).card = 1 := by
    rw [p.vx,inter_union_distrib_left,c,card_union_of_disjoint] at q
    · rw [card_singleton] at q;omega
    rw [← c]
    exact p.ea.mono inter_subset_right inter_subset_right
  obtain ⟨d,u⟩ := card_eq_one.mp g
  have f : (A \ U).card = 1 := by
    have := card_sdiff_add_card_inter A U
    rw [inter_comm, g,p.asize] at this
    omega
  obtain ⟨b,w⟩ := card_eq_one.mp f
  refine ⟨d,b,c,u,?_,(mem_sdiff.mp (show b ∈ A \ U from w ▸ mem_singleton_self _)).2⟩
  ext i
  have l := Finset.ext_iff.mp u i
  have k := Finset.ext_iff.mp w i
  simp only [mem_sdiff,mem_inter,mem_insert,mem_singleton] at l k ⊢
  grind

theorem Slice.first (l : Slice U E A a d b) : a ∈ U ∩ E :=
  l.core.symm ▸ mem_singleton_self _

theorem Slice.second (l : Slice U E A a d b) : d ∈ U ∩ A :=
  l.marked.symm ▸ mem_singleton_self _

theorem Slice.different (l : Slice U E A a d b) : d ≠ b :=
  fun eq => l.new (eq ▸ (mem_inter.mp l.second).1)

theorem Slice.last (l : Slice U E A a d b) : b ∈ A := by
  rw [l.tail];simp

theorem Slice.pair (l : Slice U E A a d b) (p : Rect R G tip V W E A B h) :
    U ∩ V = {a,d} := by
  rw [p.vx,inter_union_distrib_left,l.core,l.marked]
  simp

theorem Slice.away (l : Slice U E A a d b) (p : Rect R G tip V W E A B h) : a ≠ d :=
  fun f => disjoint_left.mp p.ea (mem_inter.mp l.first).2 (f.symm ▸ (mem_inter.mp l.second).2)

theorem Slice.split (l : Slice U E A a d b) (p : Rect R G tip V W E A B h) :
    (U ∩ V).card = 2 := by rw [l.pair p,card_pair (l.away p)]

theorem Slice.diagonal (l : Slice U E A a d b) (p : Rect R G tip V W E A B h) :
    wants U V (· ≠ b) ⊆ strips E A := by
  intro S i
  obtain ⟨_,x,q,n,rfl⟩ := want.mp i
  obtain ⟨v,u⟩ := mem_sdiff.mp q
  rw [p.vx,mem_union] at v
  have r : x ∈ E := by
    apply v.resolve_right
    intro k
    rw [l.tail,mem_insert,mem_singleton] at k
    exact u ((k.resolve_right n).symm ▸ (mem_inter.mp l.second).1)
  have f : x ≠ a := fun e => u (e.symm ▸ (mem_inter.mp l.first).1)
  have e : ({x,a} : Finset α) = E := eq_of_subset_of_card_le
    (insert_subset r (singleton_subset_iff.mpr (mem_inter.mp l.first).2))
    (by rw [p.es,card_pair f])
  refine mem_strips.mpr ⟨d,(mem_inter.mp l.second).2,?_⟩
  rw [l.pair p,← e]
  ext i
  simp only [mem_insert,mem_singleton]
  grind

end Sauer.Rigidity
