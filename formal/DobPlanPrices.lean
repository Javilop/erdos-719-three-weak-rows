import DobPlanKill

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

theorem Booking.individual (p : Booking R G D tip C) (i : U ∈ R \ D)
    (b : Rebate R G tip C U U) : Saves R G 3 := by
  apply p.trade (V := U) (singleton_subset_iff.mpr i)
    (X := ∅) (fun _ x => (notMem_empty _ x).elim) (by rw [card_empty,card_singleton])
  intro V v
  rwa [mem_singleton.mp v,union_empty]

theorem Booking.together (p : Booking R G D tip C) (i : U ∈ R \ D) (j : V ∈ R \ D)
    (g : U ≠ V) (x : Dual R G U)
    (b : Rebate R G tip (C ∪ {proposal R G tip U}) V V) : Saves R G 3 := by
  have t := p.rest _ i
  have l : Uniform 3 ({proposal R G tip U} : Family α) := by
    intro S s
    rw [mem_singleton.mp s]
    exact t.proposal_card x
  apply p.trade (V := V) (insert_subset i (singleton_subset_iff.mpr j)) l
    (by rw [card_singleton,card_pair g])
  intro W w
  rcases mem_insert.mp w with rfl|e
  · exact t.rebate x (fun _ _ => mem_union_right _ (mem_singleton_self _)) _
  rwa [mem_singleton.mp e]

structure Fixed (R G D : Family α) (tip : Finset α → α) (C : Family α) :
    Prop extends Booking R G D tip C where
  stop : ¬Saves R G 3

theorem Fixed.plain (p : Fixed R G D tip C) (i : U ∈ R \ D) :
    ¬Middle R G U := by
  intro b
  obtain ⟨L,u,h,k⟩ := (p.rest _ i).middle b
  exact p.stop (p.toBooking.individual i ⟨L,u,k,
    fun _ t s => (h _ t s).mono subset_union_right,fun n => (n rfl).elim⟩)

theorem Fixed.expensive (p : Fixed R G D tip C) (i : U ∈ R \ D) (x : Dual R G U) :
    proposal R G tip U ∉ C := fun h =>
  p.stop (p.toBooking.individual i ((p.rest _ i).rebate x (fun _ _ => h) U))

theorem Fixed.ricochet (p : Fixed R G D tip C) (i : U ∈ R \ D) (x : Dual R G U) :
    ∃ V ∈ D, Arrow R G tip U V := by
  have m := p.rest _ i
  have y : ∃ T, Extra R G tip U T := by
    by_contra v
    exact p.stop (p.toBooking.individual i (m.rebate x (fun _ t => (v ⟨_,t⟩).elim) U))
  obtain ⟨T,k⟩ := y
  obtain ⟨V,j,a⟩ := m.open_arrow k
  by_cases q : V ∈ D
  · exact ⟨V,q,a⟩
  have z := mem_sdiff.mpr ⟨j,q⟩
  have w : U ≠ V := by
    intro e
    subst V
    exact m.top.out a.fresh
  exact (p.stop (p.toBooking.together i z w x
    ((p.rest _ z).collect (mem_union_right _ (mem_singleton_self _))
      (m.proposal_card x) a.2))).elim

theorem Fixed.distinguish (p : Fixed R G D tip C) (i : U ∈ R \ D) (j : V ∈ R \ D)
    (x : Dual R G U) (y : Dual R G V)
    (e : proposal R G tip U = proposal R G tip V) : U = V := by
  by_contra n
  exact p.stop (p.toBooking.together i j n x ((p.rest _ j).rebate y
    (fun _ _ => mem_union_right _ (mem_singleton.mpr e.symm)) V))

end Sauer.Rigidity
