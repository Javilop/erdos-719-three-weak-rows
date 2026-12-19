import DobDetourCore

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

structure Parallel (R G : Family α) (tip : Finset α → α) (V W A B : Finset α) : Prop where
  first : Loop R G tip V W
  second : Loop R G tip A B
  av : A ≠ V
  aw : A ≠ W
  bv : B ≠ V
  bw : B ≠ W

theorem Parallel.swap (q : Parallel R G tip V W A B) : Parallel R G tip A B V W :=
  ⟨q.second,q.first,q.av.symm,q.bv.symm,q.aw.symm,q.bw.symm⟩

theorem Parallel.left (q : Parallel R G tip V W A B) : Parallel R G tip W V A B :=
  ⟨q.first.flip,q.second,q.aw,q.av,q.bw,q.bv⟩

theorem Parallel.right (q : Parallel R G tip V W A B) : Parallel R G tip V W B A :=
  ⟨q.first,q.second.flip,q.bv,q.bw,q.av,q.aw⟩

theorem Scarce.parallel_of_aside (m : Scarce R G tip) (q : Aside R G tip V W A B) :
    ∃ S L, Parallel R G tip V W S L := by
  obtain ⟨S,u⟩ := m.moves q.loop q.link.target
  obtain ⟨L,h⟩ := m.ends q.link u
  obtain ⟨v,w⟩ := q.forward m u
  refine ⟨S,L,q.loop,h,v,w,?_,?_⟩
  · intro l;subst L
    exact w (q.loop.unique m.toTops h.flip).symm
  intro l;subst L
  exact v (q.loop.flip.unique m.toTops h.flip).symm

theorem Scarce.one_hub (m : Scarce R G tip) (t : Twins R G tip V W A B)
    (q : Loop R G tip P Q)
    (f : ∀ X, Node R G X → X ≠ P → Link R G tip X P) : False := by
  have free {X Y} (p : Peers R G tip X Y) : P ≠ X := by
    intro i
    subst P
    exact (f Y p.v p.distinct.symm).far m.toTops p.eq.symm
  refine m.aim_four t q.to.source.row (free t.x) (free t.x.flip) (free t.y) (free t.y.flip) ?_
  intro X i L j r
  obtain ⟨Y,p⟩ := t.four.2.2 _ i
  exact (f _ p.u (free p).symm).dest m.toTops j r

theorem Scarce.parallel (m : Scarce R G tip) (t : Twins R G tip V W A B) :
    ∃ P Q S L, Parallel R G tip P Q S L := by
  obtain ⟨P,Q,q⟩ := m.must_cycle t
  by_contra! h
  have hit {X} (x : Node R G X) (p : X ≠ P) (r : X ≠ Q) :
      Link R G tip X P ∨ Link R G tip X Q := by
    by_contra! n
    obtain ⟨Y,d|d⟩ := m.aside q x p r n.1 n.2
    · obtain ⟨S,L,j⟩ := m.parallel_of_aside d
      exact h _ _ _ _ j
    obtain ⟨S,L,j⟩ := m.parallel_of_aside d
    exact h _ _ _ _ j
  by_cases f : ∀ X, Node R G X → X ≠ P → Link R G tip X P
  · exact m.one_hub t q f
  push Not at f
  obtain ⟨X,x,u,l⟩ := f
  have v : X ≠ Q := fun e => l (e.symm ▸ q.fro)
  have w := (hit x u v).resolve_left l
  refine m.one_hub t q.flip ?_
  intro Y y k
  by_cases g : Y = P
  · subst Y;exact q.to
  exact (hit y g k).resolve_left (fun j => m.opposite q j w k u)

end Sauer.Rigidity
