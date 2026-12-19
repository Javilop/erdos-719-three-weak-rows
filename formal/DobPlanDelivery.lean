import DobPlanOne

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

/-- A purchase in the rich part, meeting all ordinary rows'
    possible demands after one deletion is left unpaid at U. -/
structure Quota (R G D : Family α) (tip : Finset α → α) (C : Family α)
    (U : Finset α) (d : α) : Prop extends Receipts R G D tip C where
  uni : Uniform 3 C
  bound : C.card + 2 ≤ 3 * R.card
  orders : ∀ V ∈ R \ D, d ∉ V → defaultBill U V ⊆ C

theorem Booking.quota (p : Booking R G D tip C) (U : Finset α) (d : α) :
    ∃ Y, C ⊆ Y ∧ Quota R G D tip Y U d := by
  choose! parts u l h q using fun V (j : V ∈ R \ D) =>
    prescribed_all (p.toData.size (mem_sdiff.mp j).1) (p.rest _ j).top.out
      ((wants_two (U := U) (p.toData.size (mem_sdiff.mp j).1) (fun _ => True)).up (subset_insert _ _))
  let Y := (R \ D).biUnion parts
  have c : Uniform 3 Y := bundle_uniform u
  have s (V) (i : V ∈ R \ D) : Honest G tip V (C ∪ Y) :=
    fun _ t a => (h _ i _ (p.uniform _ t) a).mono ((bundle_sub parts i).trans subset_union_right)
  refine ⟨_,subset_union_left,p.increase subset_union_left s,?_,?_,?_⟩
  · exact fun _ j => (mem_union.mp j).elim (p.uniformC _) (c _)
  · have b : Y.card ≤ 3 * (R \ D).card := by
      simpa only [sum_const_zero,Nat.add_zero] using bundle_cost (charge := fun _ => 0) q
    rw [card_sdiff_of_subset p.rows] at b
    have := card_le_card p.rows
    have := card_union_le C Y
    have := p.price
    omega
  exact fun _ j _ => (l _ j).trans ((bundle_sub parts j).trans subset_union_right)

structure Arrear (R D : Family α) (U : Finset α) (d : α) (C : Family α)
    (T : Finset α) (x : α) : Prop where
  owner : Owner U T d x
  hit : ∃ V ∈ R, Touch V T
  books : ∀ V ∈ R, Touch V T → V ∈ D
  unpaid : ¬Pays C T

theorem Quota.overdue (p : Quota R G D tip C U d) (a : Residue M F U R G)
    (n : ¬Saves M F 2) (i : d ∈ U) (v : d ∉ marks M F U) (q : Covers G C) :
    ∃ T ∈ F, ∃ x, Arrear R D U d C T x := by
  by_contra! h
  obtain ⟨z,k,f⟩ := keep_size (a.toData.size a.row) (singleton_subset_iff.mpr i)
    (by rw [card_singleton];decide)
  refine n ⟨C ∪ kept U {d},fun _ j => (mem_union.mp j).elim (p.uni _) (z _),?_,?_⟩
  · intro T t
    by_cases g : Touch U T
    case neg => exact Pays.mono (q _ (a.keep.mpr ⟨t,g⟩)) subset_union_left
    by_cases b : Pays (kept U {d}) T
    · exact b.mono subset_union_right
    have y : T ≠ U := fun w => b (w.symm ▸ k)
    obtain ⟨e,x,o⟩ := a.toData.outside a.row t (a.stuck t g y) g
    have l : Owner U T d x := mem_singleton.mp (lost o b) ▸ o
    have np : ¬Private M F U T :=
      fun r => v (marked.mpr ⟨i,T,r,l.not_hole⟩)
    by_contra w
    have j : ¬Pays C T := fun s => w (s.mono subset_union_left)
    refine h _ t x ⟨l,a.another t g y np,?_,j⟩
    intro V u r
    have z := a.joint u t r l
    exact Classical.byContradiction fun e =>
      j (z.paid (p.orders _ (mem_sdiff.mpr ⟨u,e⟩) z.away) True.intro)
  have := p.bound
  have := card_union_le C (kept U {d})
  rw [card_singleton] at f
  rw [a.size]
  omega

end Sauer.Rigidity
