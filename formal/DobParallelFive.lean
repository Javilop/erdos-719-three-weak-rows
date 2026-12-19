import DobExhibit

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

theorem Aligned.arrange (q : Aligned R G tip V W A B) (m : Scarce R G tip)
    (dx : d ∈ marks R G A) (fx : f ∈ marks R G A) (ne : d ≠ f)
    (xv : x ∈ marks R G V) (yw : y ∈ marks R G W) (ui : u ∈ Core R G V) :
    FiveCols (Core R G V) (Core R G W) (marks R G V) (marks R G A)
      x y d f (tip V) (tip W) u := by
  refine ⟨(q.first.to.source.core m.toData).le,(q.first.to.target.core m.toData).le,
    fun _ i => disjoint_left.mp (q.base m.toTops) i,fun _ r => (mem_sdiff.mp r).2,?_,
    fun _ i => disjoint_left.mp (q.no_core m.toTops).symm i,
    fun _ i => disjoint_left.mp (q.hub m).symm i,
    fun _ i => disjoint_left.mp (q.corner m).both i,xv,?_,dx,fx,ne,
    q.first.flip.next m.toTops,q.first.next m.toTops,ui⟩
  · intro i r
    rw [q.same m] at r
    exact (mem_sdiff.mp r).2
  rwa [q.first.common m.toTops]

theorem Aligned.impossible (q : Aligned R G tip V W A B) (m : Scarce R G tip) : False := by
  let D := discard R V W A B
  have sub : D ⊆ R := fun _ j => (discard_mem.mp j).1
  have left : D ⊆ others R V A := fun _ j =>
    Rigidity.other.mpr ⟨sub j,(discard_mem.mp j).2.1,(discard_mem.mp j).2.2.2.1⟩
  have right : D ⊆ others R W B := fun _ j =>
    Rigidity.other.mpr ⟨sub j,(discard_mem.mp j).2.2.1,(discard_mem.mp j).2.2.2.2⟩
  have pos : 0 < (marks R G A).card := by
    rw [show (marks R G A).card = 2 from q.second.to.source.dual]
    decide
  obtain ⟨d,r⟩ := card_pos.mp pos
  obtain ⟨f,s,n,_⟩ := twin q.second.to.source.dual r
  obtain ⟨x,i,t⟩ := q.edge m r
  have dB := (show d ∈ marks R G B by rwa [← q.second.common m.toTops])
  have fB := (show f ∈ marks R G B by rwa [← q.second.common m.toTops])
  obtain ⟨y,j,l⟩ := q.flip.edge m fB
  have a := q.second.to.source.marked m.toTops r s n
  have b := q.second.to.target.marked m.toTops fB dB n.symm
  rw [← q.left_eq,← q.same m] at a
  rw [← q.right_eq,← q.flip.same m] at b
  obtain ⟨u,k,w⟩ := q.first.to.witness m.toTops
  exact (q.arrange m r s n.symm i j k).exchange m.toData sub discard_count
    ⟨t.1,t.2.reduce left⟩ ⟨l.1,l.2.reduce right⟩
    ⟨a.mem,PrivateDiscard sub (fun i => (discard_mem.mp i).2.2.2.1 rfl) a⟩
    ⟨b.mem,PrivateDiscard sub (fun i => (discard_mem.mp i).2.2.2.2 rfl) b⟩
    ⟨w.1,Isolated.charge w m.toTops q.first.to⟩

theorem Scarce.lone (m : Scarce R G tip) : LoneTip R G tip := by
  intro V W A B i j
  by_contra n
  obtain ⟨P,Q,S,L,r⟩ := m.parallel ⟨i,j,n⟩
  rcases r.align m with k|k <;> exact k.impossible m

end Sauer.Rigidity
