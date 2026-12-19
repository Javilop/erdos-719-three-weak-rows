import DobForkReceipts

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

theorem Ordinary.insure (p : Ordinary R G tip U) (E : Finset α) :
    ∃ C : Family α, Uniform 3 C ∧ C.card ≤ 3 ∧ Honest G tip U C ∧
      (E ∈ G → Touch U E → Pays C E) := by
  by_cases z : E ∈ G ∧ Touch U E
  · obtain ⟨S,j,u,t⟩ := z.2.common (p.toData.size p.row)
    have h : Prescribed (insert (tip U) U) {S} := by
      refine ⟨?_,?_,by rw [card_singleton];decide⟩
      · intro P i;rw [mem_singleton.mp i,j]
      intro P i
      rw [mem_singleton.mp i]
      exact u.trans (subset_insert _ _)
    obtain ⟨C,c,k,r,f⟩ := prescribed_all (p.toData.size p.row) p.top.out h
    exact ⟨C,c,f,fun _ b l => r _ (p.uniform _ b) l,
      fun _ _ => ⟨_,k (mem_singleton_self _),t⟩⟩
  obtain ⟨C,c,k,r,_⟩ := p.ordinary
  exact ⟨C,c,k,r,fun a b => (z ⟨a,b⟩).elim⟩

theorem Forked.guarantee (p : Forked R G tip V W A B d g b c e f) (E : Finset α) :
    ∃ C : Family α, Receipts R G {V,W} tip C ∧
      discountPair V W A B d g b c e ⊆ C ∧
      (∀ U ∈ others (remains R {V,W}) A B, E ∈ G → Touch U E → Pays C E) ∧
      ∃ T ∈ G, ¬Pays C T := by
  let L := others (remains R {V,W}) A B
  let X := discountPair V W A B d g b c e
  have v : L.card + 4 = R.card := by
    have i : ({A,B} : Family α) ⊆ remains R {V,W} :=
      insert_subset p.cp.left (singleton_subset_iff.mpr p.cp.right)
    have q := card_sdiff_add_card_eq_card i
    have r := card_sdiff_add_card_eq_card p.shelf.rows
    rw [card_pair p.cp.distinct] at q
    rw [card_pair p.toMirror.different] at r
    change L.card + 2 = _ at q
    change (remains R {V,W}).card + 2 = R.card at r
    omega
  choose! parts c k z w using fun U (j : U ∈ L) =>
    (p.shelf.rest _ (other.mp j).1).insure E
  let Y := X ∪ L.biUnion parts
  have xy : X ⊆ Y := subset_union_left
  have s (U) (i : U ∈ L) : parts U ⊆ Y := (bundle_sub parts i).trans subset_union_right
  have h : Receipts R G {V,W} tip Y := by
    refine p.bill.toBooking.increase (subset_union_left.trans (subset_union_left.trans xy)) ?_
    intro U i T t b
    by_cases a : U = A
    · subst U;exact (p.both.1 _ t b).mono xy
    by_cases a' : U = B
    · subst U;exact (p.both.2 _ t b).mono xy
    have j : U ∈ L := other.mpr ⟨i,a,a'⟩
    exact (z _ j _ t b).mono (s _ j)
  refine ⟨Y,h,xy,fun _ j i u => (w _ j i u).mono (s _ j),?_⟩
  by_contra! no
  refine p.stop ⟨Y,fun _ j => (mem_union.mp j).elim (p.pair_u _) (bundle_uniform c _),no,?_⟩
  have b : (L.biUnion parts).card ≤ 3 * L.card := by
    simpa only [sum_const_zero,Nat.add_zero] using bundle_cost (charge := fun _ => 0) k
  have t : X.card ≤ 9 := discountPair_le
  have o : Y.card ≤ X.card + (L.biUnion parts).card := card_union_le _ _
  omega

end Sauer.Rigidity
