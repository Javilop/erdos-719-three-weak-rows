import DobForkCoupon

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

theorem Forked.double_loss (p : Forked R G tip V W A B d g b c e f)
    (l : Lost R G {V,W} tip C T) :
    (A ∈ contacts R T ∧ ¬Two R G T A) ∧ (B ∈ contacts R T ∧ ¬Two R G T B) := by
  have arm {U} (i : U ∈ contacts R T) (n : U ∉ ({V,W} : Family α)) (q : ¬Two R G T U) :
      U = A ∨ U = B :=
    p.toCouple.limited p.cp.left p.cp.right p.dualA p.dualB p.cp.distinct
      (mem_sdiff.mpr ⟨(in_contact.mp i).1,n⟩) (l.exposed i n q).1
  constructor
  · by_contra v
    have r {U} (i : U ∈ contacts R T) (n : U ∉ ({V,W} : Family α)) (q : ¬Two R G T U) :
        U = B := (arm i n q).resolve_left (fun h => v (h ▸ And.intro i q))
    exact l.spill (fun _ i n _ j w x y => (r i n x).trans (r j w y).symm)
  by_contra v
  have r {U} (i : U ∈ contacts R T) (n : U ∉ ({V,W} : Family α)) (q : ¬Two R G T U) :
      U = A := (arm i n q).resolve_right (fun h => v (h ▸ And.intro i q))
  exact l.spill (fun _ i n _ j w x y => (r i n x).trans (r j w y).symm)

theorem Forked.half (p : Forked R G tip V W A B d g b c e f)
    (l : Lost R G {V,W} tip C T) (k : A.erase b ∈ C) :
    b ∈ T ∧ A ∩ B ⊆ T := by
  obtain ⟨i,n⟩ := (p.double_loss l).1
  obtain ⟨a,x,o,r⟩ := l.coordinates i (mem_sdiff.mp p.cp.left).2
  have h := ((p.shelf.rest _ p.cp.left).low o r n).2
  have v : b ≠ a := by
    rintro rfl
    exact l.fail ⟨_,k,by rw [o.eq];exact subset_insert _ _⟩
  refine ⟨o.mem.mpr (.inr ⟨v,(p.showA _).mpr (.inr (.inl rfl))⟩),?_⟩
  intro u j
  have z : u ∈ Core R G A := p.coreA.symm ▸ j
  exact o.mem.mpr (.inr ⟨fun y => (mem_sdiff.mp z).2 (y.symm ▸ h),(mem_inter.mp j).1⟩)

theorem Forked.force (p : Forked R G tip V W A B d g b c e f) :
    Corner G (others R A B) (A ∩ B) b e := by
  let E := insert b (insert e (A ∩ B))
  obtain ⟨C,j,h,y,T,t,n⟩ := p.guarantee E
  have l : Lost R G {V,W} tip C T := ⟨j,t,n⟩
  have r : Lost R G {W,V} tip C T := by rw [pair_comm W V];exact l
  obtain ⟨bT,k⟩ := p.half l (h (by simp [discountPair,lot]))
  have eT := (p.flip.half r (h (by simp [discountPair,lot]))).1
  have m : b ∈ V := (mem_erase.mp p.view.bu).2
  have x : e ∈ W := (p.showW _).mpr (.inr (.inr (.inl rfl)))
  have o : b ∉ insert e (A ∩ B) := fun i =>
    (mem_insert.mp i).elim (fun z => p.left.left.add (z ▸ m)) (fun w => disjoint_left.mp p.shy w m)
  have f : e ∉ A ∩ B := fun i => disjoint_left.mp p.off i x
  have z : E = T := eq_of_subset_of_card_le (insert_subset bT (insert_subset eT k))
    (by rw [p.shelf.uniform _ t,card_insert_of_notMem o,card_insert_of_notMem f,p.cp.core])
  change E ∈ G ∧ Isolated (others R A B) E
  rw [z]
  refine ⟨t,⟨?_⟩⟩
  intro S i u
  obtain ⟨v,a,b⟩ := other.mp i
  have q : S ∉ ({V,W} : Family α) := by
    intro w
    have ht := (p.double_loss l).1
    have left := (l.exposed ht.1 (mem_sdiff.mp p.cp.left).2 ht.2).2.2 _ (in_contact.mpr ⟨v,u⟩)
    rw [p.focus] at left
    rcases mem_insert.mp w with rfl|e
    · exact left p.left.left.old
    rw [mem_singleton.mp e] at left
    exact left p.right.left.old
  rw [z] at y
  exact n (y _ (other.mpr ⟨mem_sdiff.mpr ⟨v,q⟩,a,b⟩) t u)

end Sauer.Rigidity
