import DobSerial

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

theorem Scarce.corner_hit (m : Scarce R G tip) (p : CornerPair R G tip V W)
    (q : Peers R G tip A B) : V = A ∨ W = A := by
  by_contra! h
  have a := m.lone p.toPeers q
  have l := m.coordinated p.toPeers (p.toPeers.u.close q.u a h.1) h.2
  have r := m.coordinated p.toPeers.flip (p.toPeers.v.close q.u (p.eq.symm.trans a) h.2) h.1
  have k : marks R G V ∪ marks R G W ⊆ marks R G A := by
    intro x i
    rcases mem_union.mp i with j|j
    · exact (mem_union.mp (l j)).resolve_left (disjoint_left.mp p.both j)
    exact (mem_union.mp (r j)).resolve_left (disjoint_left.mp p.both.symm j)
  have := card_le_card k
  rw [card_union_of_disjoint p.both,show (marks R G V).card = 2 from p.small,
    show (marks R G W).card = 2 from p.other,show (marks R G A).card = 2 from q.small] at this
  omega

theorem Scarce.orderly (m : Scarce R G tip) : Orderly R G tip := by
  refine ⟨fun p j u => m.no_match p j u,fun p q d => m.coordinated p q d,?_⟩
  intro V W A B p q
  have i := m.corner_hit p q.toPeers
  have j := m.corner_hit p q.toPeers.flip
  have n := q.distinct
  grind

theorem Residue.tail3 (a : Residue M F U R G) (p : Saves R G 3) : Saves M F 2 := by
  obtain ⟨C,c,h,s⟩ := p
  obtain ⟨X,x,q,t⟩ := a.toData.pay_deleted (singleton_subset_iff.mpr a.row)
  refine ⟨C ∪ X,fun T i => (mem_union.mp i).elim (c T) (x T),?_,?_⟩
  · intro T i
    by_cases b : T ∈ G
    · exact Pays.mono (h _ b) subset_union_left
    exact (t _ i (a.family ▸ b)).mono subset_union_right
  have := card_union_le C X
  rw [card_singleton] at q
  rw [a.size]
  omega

/-- Deleting the weak row exposes only tops. No bound on the number of rows. -/
theorem Residue.top_double (a : Residue M F U R G) (m : Tops R G tip) : Saves M F 2 := by
  by_cases q : Saves R G 3
  · exact a.tail3 q
  exact (Scarce.orderly ⟨m,q⟩).double m a

end Sauer.Rigidity
