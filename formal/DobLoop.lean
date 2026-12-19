import DobSink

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

theorem Scarce.must_cycle (m : Scarce R G tip) (t : Twins R G tip V W A B) :
    ∃ S L, Loop R G tip S L := by
  by_contra! h
  have terminal {P Q} (s : Link R G tip P Q) : Sink R G tip Q := by
    refine ⟨s.target,?_⟩
    intro L q
    obtain ⟨X,z⟩ := m.ends s q
    exact h _ _ z
  by_cases z : ∃ X Y, Link R G tip X Y
  · obtain ⟨X,Y,p⟩ := z
    have forced {L} (l : Node R G L) (n : Y ≠ L) : Link R G tip L Y := by
      by_cases e : ∃ P, Link R G tip L P
      · obtain ⟨P,u⟩ := e
        exact (m.sink p (terminal p) (terminal u)).symm ▸ u
      exact (n (m.sink p (terminal p) ⟨l,fun _ x => e ⟨_,x⟩⟩)).elim
    have free {P Q} (s : Peers R G tip P Q) : Y ≠ P := by
      intro i
      subst P
      exact (forced s.v s.distinct).far m.toTops s.eq.symm
    refine m.aim_four t p.target.row (free t.x) (free t.x.flip) (free t.y) (free t.y.flip) ?_
    intro L i P j f
    obtain ⟨Q,s⟩ := t.four.2.2 _ i
    exact (forced s.u (free s)).dest m.toTops j f
  have f {P} (p : Node R G P) : Sink R G tip P := ⟨p,fun _ e => z ⟨_,_,e⟩⟩
  exact m.no_sinks t (f t.x.u) (f t.x.v) (f t.y.u) (f t.y.v)

theorem Loop.common (q : Loop R G tip V W) (m : Tops R G tip) :
    marks R G V = marks R G W := by rw [q.to.pair m,q.fro.pair m,inter_comm]

theorem Loop.next (q : Loop R G tip V W) (m : Tops R G tip) : tip W ∈ Core R G V :=
  mem_sdiff.mpr ⟨q.fro.arrow.fresh,fun i => (m.top _ q.to.target.row).out (q.to.mark_sub i)⟩

theorem Loop.unique (q : Loop R G tip V W) (m : Tops R G tip)
    (p : Loop R G tip V A) : W = A := p.to.dest m q.to.target.row q.to.arrow

/-- Two leaves entering opposite ends of one cycle, plus
one cycle sender, always pay for three. -/
theorem Scarce.opposite (m : Scarce R G tip) (q : Loop R G tip V W)
    (p : Link R G tip A V) (r : Link R G tip B W)
    (a : A ≠ W) (b : B ≠ V) : False := by
  have ab : A ≠ B := by
    rintro rfl
    exact (q.to.diff m.toTops) (r.dest m.toTops p.target.row p.arrow)
  have f : Triad R G A V B := ⟨p.source,p.target,r.source,p.diff m.toTops,ab,b.symm⟩
  refine m.stop (f.three m.toTops (p.under m.toTops B) (p.off m.toTops r.source.row b _)
    (fun h => q.to.diff m.toTops (r.dest m.toTops p.target.row h.2.1)) (q.to.off m.toTops p.source.row a _) (p.free m.toTops) ?_ ?_)
  · intro X Y l k t
    obtain rfl := p.dest m.toTops l.target.row l.arrow
    obtain rfl := r.dest m.toTops k.target.row k.arrow
    exact q.to.far m.toTops t.eq
  intro X Y l k t
  exact t.distinct ((q.to.dest m.toTops l.target.row l.arrow).trans
    (r.dest m.toTops k.target.row k.arrow).symm)

end Sauer.Rigidity
