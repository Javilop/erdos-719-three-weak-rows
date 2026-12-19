import DobPlanPeel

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

theorem Fixed.aligned_in (p : Fixed R G D tip C) (a : InBook R G D tip V) (v : V ∈ R)
    (b : Peers (remains R D) (backroom G D) tip U W)
    (q : Peers (remains R D) (backroom G D) tip U S) (d : W ≠ S) :
    marks (remains R D) (backroom G D) U ⊆
      marks (remains R D) (backroom G D) W ∪ marks (remains R D) (backroom G D) S := by
  intro x i
  have t := p.toShelves.remove
  have z : x ∈ V := p.toShelves.inherit a b.left b.small (mem_insert_of_mem i)
  by_contra k
  have e : x ≠ tip U := fun u => (t.top _ b.left).out (u ▸ mark_sub i)
  have f {A} (u : Node (remains R D) (backroom G D) A) (g : tip U = tip A)
      (y : x ∉ marks (remains R D) (backroom G D) A) :
      proposal (remains R D) (backroom G D) tip A = V.erase x := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro l h
      refine mem_erase.mpr ⟨?_,p.toShelves.inherit a u.row u.dual h⟩
      intro c
      exact (mem_insert.mp (show x ∈ proposal (remains R D) (backroom G D) tip A from c ▸ h)).elim
        (fun w => e (w.trans g.symm)) y
    rw [card_erase_of_mem z,p.toData.size v,t.proposal_card u.row u.dual]
  exact p.unique_base b.right q.right b.other q.other d
    ((f b.v b.eq (fun e => k (mem_union_left _ e))).trans
      (f q.v q.eq (fun e => k (mem_union_right _ e))).symm)

theorem Fixed.no_rectangle (p : Fixed R G D tip C) (a : InBook R G D tip V)
    (v : V ∈ R) (q : CornerPair (remains R D) (backroom G D) tip U W) : False := by
  let L := marks (remains R D) (backroom G D)
  have x := p.toShelves.inherit a q.left q.small
  have y := p.toShelves.inherit a q.right q.other
  have h : tip U ∈ V := x (mem_insert_self _ _)
  have z : L U ∪ L W ⊆ V.erase (tip U) := by
    intro i j
    rcases mem_union.mp j with b|b
    · exact mem_erase.mpr ⟨fun e => (p.toShelves.remove.top _ q.left).out (e ▸ mark_sub b),
        x (mem_insert_of_mem b)⟩
    exact mem_erase.mpr ⟨fun e => (p.toShelves.remove.top _ q.right).out
      ((e.trans q.eq) ▸ mark_sub b),y (mem_insert_of_mem b)⟩
  have k := card_le_card z
  rw [card_union_of_disjoint q.both,card_erase_of_mem h,p.toData.size v,
    show (L U).card = 2 from q.small,show (L W).card = 2 from q.other] at k
  omega

theorem Fixed.solo_all (p : Fixed R G {V} tip C) :
    AllTops (remains R {V}) (backroom G {V}) tip := by
  have a := p.in_one
  have v := p.rows (mem_singleton_self V)
  have o : Orderly (remains R {V}) (backroom G {V}) tip :=
    ⟨fun _ i u _ => p.plain_tail i u,fun b q d => p.aligned_in a v b q d,
     fun q _ => (p.no_rectangle a v q).elim⟩
  intro T t
  by_contra z
  push Not at z
  obtain ⟨_,_,j,_⟩ := o.pair ⟨t,z⟩ p.toShelves.remove
  exact p.no_rectangle a v j

end Sauer.Rigidity
