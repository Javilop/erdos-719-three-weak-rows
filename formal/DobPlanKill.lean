import DobPlanBuy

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

def Rebate (R G : Family α) (tip : Finset α → α) (Y : Family α) (U V : Finset α) :=
  ∃ X : Family α, Uniform 3 X ∧ X.card ≤ 2 ∧ Honest G tip U (Y ∪ X) ∧
    (U ≠ V → Dual R G U → Spent R G U (Y ∪ X))

theorem Ordinary.rebate (q : Ordinary R G tip U) (d : Dual R G U)
    (h : ∀ T, Extra R G tip U T → proposal R G tip U ∈ Y) (V : Finset α) :
    Rebate R G tip Y U V := by
  have b := q.toData.stamped_list q.row d
  exact ⟨_,b.1,b.2.2,q.offer d h,fun _ _ _ a => mem_union_right _ (stamped_mark a)⟩

theorem Ordinary.collect (m : Ordinary R G tip U) (e : S ∈ Y)
    (k : S.card = 3) (a : S ⊆ U) : Rebate R G tip Y U U := by
  have p : Prescribed (insert (tip U) U) {S} := by
    refine ⟨?_,?_,by rw [card_singleton];decide⟩
    · intro A i;rw [mem_singleton.mp i,k]
    intro A i
    rw [mem_singleton.mp i]
    exact a.trans (subset_insert _ _)
  obtain ⟨C,c,b,h,z⟩ := prescribed_all (m.toData.size m.row) m.top.out p
  have j := singleton_subset_iff.mp b
  have q : C ⊆ Y ∪ C.erase S := by
    intro P v
    by_cases g : P = S
    · exact mem_union_left _ (g.symm ▸ e)
    exact mem_union_right _ (mem_erase.mpr ⟨g,v⟩)
  refine ⟨C.erase S,fun _ i => c _ (mem_of_mem_erase i),?_,
    fun _ t u => (h _ (m.uniform _ t) u).mono q,fun i => (i rfl).elim⟩
  rw [card_erase_of_mem j]
  omega

theorem Booking.trade (p : Booking R G D tip C) (a : Z ⊆ R \ D) (b : Uniform 3 X)
    (h : X.card + 1 ≤ Z.card) (z : ∀ U ∈ Z, Rebate R G tip (C ∪ X) U V) :
    Saves R G 3 := by
  let Y := C ∪ X
  have f (U) (i : U ∈ R \ D) :
      ∃ L, Uniform 3 L ∧ L.card + fee Z U ≤ 3 ∧ Honest G tip U (Y ∪ L) ∧
        (U ≠ V → Dual R G U → Spent R G U (Y ∪ L)) := by
    by_cases s : U ∈ Z
    · obtain ⟨L,c,k,g,l⟩ := z U s
      exact ⟨L,c,by rw [fee,if_pos s];omega,g,l⟩
    obtain ⟨L,c,k,g,l⟩ := (p.rest _ i).ordinary
    exact ⟨L,c,by simpa [fee,s] using k,fun _ t u => (g _ t u).mono subset_union_right,
      fun _ d _ v => mem_union_right _ (l d _ v)⟩
  choose! parts c k g l using f
  let A := Y ∪ (R \ D).biUnion parts
  have q (U) (i : U ∈ R \ D) : Y ∪ parts U ⊆ A :=
    union_subset_union Subset.rfl (bundle_sub parts i)
  have r := p.increase (show C ⊆ A from subset_union_left.trans subset_union_left)
    (fun U i _ t u => (g U i _ t u).mono (q U i))
  refine ⟨A,?_,r.at_most_one (V := V) (fun U i h w _ v =>
    q _ i (l U i h w _ v)),?_⟩
  · intro T i
    exact (mem_union.mp i).elim (fun j => (mem_union.mp j).elim (p.uniformC _) (b _))
      (bundle_uniform c _)
  have m := bundle_cost k
  rw [fee_total a,card_sdiff_of_subset p.rows] at m
  have d := card_le_card p.rows
  have o := p.price
  have v := card_union_le C X
  have w := card_union_le Y ((R \ D).biUnion parts)
  change Y.card ≤ C.card + X.card at v
  change A.card ≤ Y.card + _ at w
  omega

end Sauer.Rigidity
