import DobDetourAlign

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

theorem Aligned.together (q : Aligned R G tip V W A B) (m : Scarce R G tip)
    (l : Loop R G tip P Q) : ∃ S L, Aligned R G tip P Q S L := by
  by_cases a : P = V
  · subst P;obtain rfl := l.unique m.toTops q.first;exact ⟨_,_,q⟩
  by_cases b : P = W
  · subst P;obtain rfl := l.unique m.toTops q.first.flip;exact ⟨_,_,q.flip⟩
  have v : Q ≠ V := by
    intro z;subst Q;exact b (l.flip.unique m.toTops q.first)
  have w : Q ≠ W := by
    intro z;subst Q;exact a (l.flip.unique m.toTops q.first.flip)
  have t : Parallel R G tip V W P Q := ⟨q.first,l,a,b,v,w⟩
  rcases t.swap.align m with k|k <;> exact ⟨_,_,k⟩

theorem Aligned.cycles (q : Aligned R G tip V W A B) (m : Scarce R G tip)
    (d : Node R G S) : ∃ L, Loop R G tip S L := by
  obtain ⟨X,p⟩ := m.moves q.first d
  obtain ⟨Y,y⟩ := m.moves q.first p.target
  obtain ⟨L,h⟩ := m.ends p y
  obtain ⟨Z,T,k⟩ := q.together m h
  obtain rfl := k.unique m y
  obtain rfl := k.flip.unique m p
  exact ⟨_,h⟩

theorem Aligned.same (q : Aligned R G tip V W A B) (m : Scarce R G tip) :
    Core R G V = Core R G A := by
  rw [← q.swap.aside.common m,← q.aside.common m,inter_comm]

theorem Aligned.corner (q : Aligned R G tip V W A B) (m : Scarce R G tip) :
    CornerPair R G tip V A := by
  have a : V ∩ A = Core R G V := q.swap.aside.common m
  have b : V ∩ A = Core R G A := a.trans (q.same m)
  have k (S) : S = Core R G S ∪ marks R G S := by
    rw [Core,sdiff_union_of_subset mark_sub]
  have x (S) : Disjoint (Core R G S) (marks R G S) :=
    disjoint_left.mpr fun _ j t => (mem_sdiff.mp j).2 t
  refine ⟨q.first.to.source.close q.second.to.source q.left_eq q.av.symm,?_,?_,?_,?_,?_,?_⟩
  · rw [a];exact k _
  · rw [b];exact k _
  · rw [a,q.first.to.source.core m.toData]
  · rw [a];exact x _
  · rw [b];exact x _
  exact (q.swap.aside.away m).mono (Subset.refl _) mark_sub

end Sauer.Rigidity
