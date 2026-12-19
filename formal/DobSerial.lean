import DobParallelFive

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

theorem Scarce.clean (m : Scarce R G tip) (p : Peers R G tip V W) (S : Finset α) :
    ConflictFree R G tip V S := by
  intro X Y k _ r
  exact k.far m.toTops (m.lone p r)

theorem Scarce.no_match (m : Scarce R G tip) (p : Peers R G tip V W)
    (j : S ∈ R) (u : Middle R G S) : tip V ≠ tip S := by
  intro k
  have s := pair_senders p.left p.right p.small p.other
  have f : ∀ X ∈ ({V,W} : Family α), tip V = tip X := by
    intro X i
    rcases mem_insert.mp i with rfl|e
    · rfl
    rw [mem_singleton.mp e,p.eq]
  have z : Transfer R G tip {V,W} := by
    refine m.toTops.two_transfer s card_le_two ?_
    intro A a B b
    refine receiver_sep m.toTops s ?_ a b
    intro X x Y _ _
    rcases mem_insert.mp x with rfl|e
    · exact m.clean p _
    rw [mem_singleton.mp e]
    exact m.clean p.flip _
  have h := m.toTops.extra_middle z j u
    (fun X x v => m.toTops.different j v ((f _ x).symm.trans k))
  rw [card_pair p.distinct] at h
  exact m.stop h

theorem Scarce.triple_contact (m : Scarce R G tip) (p : Peers R G tip V W)
    (q : Peers R G tip V S) (d : W ≠ S) :
    ∃ P ∈ R, Costly R G tip V W P ∧ Costly R G tip W S P := by
  have h : Triad R G V W S := ⟨p.u,p.v,q.v,p.distinct,q.distinct,d⟩
  by_contra! e
  exact m.stop (h.three m.toTops (fun P i v w _ => e P i v w)
    (fun f => m.toTops.different q.right f.1 q.eq)
    (fun f => m.toTops.different p.right f.1 p.eq)
    (fun f => m.toTops.different p.left f.1 p.eq.symm)
    (m.clean p _) (m.clean p _) (m.clean p.flip _))

theorem Scarce.coordinated (m : Scarce R G tip) (p : Peers R G tip V W)
    (q : Peers R G tip V S) (d : W ≠ S) :
    marks R G V ⊆ marks R G W ∪ marks R G S := by
  obtain ⟨P,j,a,b⟩ := m.triple_contact p q d
  intro x i
  have z : x ∈ P := a.1.2 (mem_insert_of_mem i)
  by_contra k
  have g : x ≠ tip V := fun u => (m.top _ p.left).out (u ▸ mark_sub i)
  have f {A} (u : Node R G A) (v : tip V = tip A) (y : x ∉ marks R G A)
      (r : Arrow R G tip A P) : proposal R G tip A = P.erase x := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro l h
      refine mem_erase.mpr ⟨?_,r.2 h⟩
      intro c
      exact (mem_insert.mp (show x ∈ proposal R G tip A from c ▸ h)).elim
        (fun w => g (w.trans v.symm)) y
    rw [card_erase_of_mem z,m.toData.size j,m.toTops.proposal_card u.row u.dual]
  exact b.2.2 ((f p.v p.eq (fun e => k (mem_union_left _ e)) b.1).trans
    (f q.v q.eq (fun e => k (mem_union_right _ e)) b.2.1).symm)

end Sauer.Rigidity
