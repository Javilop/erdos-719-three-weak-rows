import DobRelay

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

theorem Rect.prime (p : Rect R G tip V W E A B h) : Dual R G V := by
  rw [Dual,p.va,p.asize]

theorem Slice.third (l : Slice U E A a d b) (p : Rect R G tip V W E A B h) :
    defaultBill U V ⊆ insert (insert b (U ∩ V)) (strips E A) := by
  intro S i
  obtain ⟨k,w,j,_,rfl⟩ := want.mp i
  by_cases f : w = b
  · subst w;exact mem_insert_self _ _
  exact mem_insert_of_mem (l.diagonal p (want.mpr ⟨k,w,j,f,rfl⟩))

theorem Slice.pay (l : Slice U E A a d b) (p : Rect R G tip V W E A B h)
    (c : Uniform 3 D) (n : D.card ≤ 3 * (R.erase V).card)
    (f : Inside (R.erase V) G tip D)
    (q : ∀ T, Extra R G tip V T → Pays D T) :
    ∃ C, Uniform 3 C ∧ C.card ≤ 3 * R.card ∧ Covers G C ∧ defaultBill U V ⊆ C ∧ D ⊆ C := by
  let X := insert (insert b (U ∩ V)) (strips E A)
  have size : (insert b (U ∩ V)).card = 3 := by
    rw [card_insert_of_notMem (fun i => l.new (mem_inter.mp i).1),l.split p]
  have x : Uniform 3 X := fun _ i =>
    (mem_insert.mp i).elim (fun e => e.symm ▸ size) (p.prescribe.1 _)
  have r : strips E A ⊆ X ∪ D := (subset_insert _ _).trans subset_union_left
  refine ⟨X ∪ D,fun _ i => (mem_union.mp i).elim (x _) (c _),?_,p.clear ?_
    (fun _ i => r (mem_image_of_mem _ i)),(l.third p).trans subset_union_left,subset_union_right⟩
  · have j := card_insert_le (insert b (U ∩ V)) (strips E A)
    have k := p.prescribe.2.2
    have := card_pos.mpr (show R.Nonempty from ⟨_,p.left⟩)
    rw [card_erase_of_mem p.left] at n
    exact (card_union_le _ _).trans (show X.card + D.card ≤ 3 * R.card by unfold X;omega)
  intro L j T t v
  by_cases i : L = V
  · subst L
    rcases p.toTops.in_top p.left t v with rfl|⟨y,o⟩
    · obtain ⟨z,k⟩ := card_pos.mp (show 0 < A.card by rw [p.asize];decide)
      have : insert z E ∈ strips E A := mem_image_of_mem _ k
      exact ⟨_,r this,p.prescribe.2.1 _ this⟩
    by_cases w : y ∈ marks R G V
    · rw [p.va] at w
      obtain ⟨z,bz,e⟩ : ∃ z ∈ A, z ≠ y := by
        obtain ⟨f,u,i,q,w⟩ := one_lt_card.mp (show 1 < A.card by rw [p.asize];decide)
        by_cases k : i = y
        · exact ⟨f,u,k ▸ w⟩
        exact ⟨i,q,k⟩
      have bt := o.mem.mpr (.inr ⟨e,p.tail bz⟩)
      refine ⟨_,r (mem_image_of_mem _ bz),insert_subset bt ?_⟩
      intro i k
      exact o.mem.mpr (.inr ⟨fun g => disjoint_left.mp p.ea k (g.symm ▸ w),p.head k⟩)
    exact (q _ ⟨t,y,w,o⟩).mono subset_union_right
  exact (f _ (mem_erase.mpr ⟨i,j⟩) _ t v).mono subset_union_right

end Sauer.Rigidity
