import DobLoop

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

structure Aside (R G : Family α) (tip : Finset α → α) (V W X Y : Finset α) : Prop where
  loop : Loop R G tip V W
  link : Link R G tip X Y
  xv : X ≠ V
  xw : X ≠ W
  yv : Y ≠ V
  yw : Y ≠ W
  eq : tip V = tip Y

theorem Scarce.aside (m : Scarce R G tip) (q : Loop R G tip V W)
    (x : Node R G A) (v : A ≠ V) (w : A ≠ W)
    (u : ¬Link R G tip A V) (o : ¬Link R G tip A W) :
    ∃ Y, Aside R G tip V W A Y ∨ Aside R G tip W V A Y := by
  by_contra! h
  have t : Triad R G V W A := ⟨q.to.source,q.to.target,x,q.to.diff m.toTops,v.symm,w.symm⟩
  have n {Y} (s : Link R G tip A Y) : Y ≠ V ∧ Y ≠ W :=
    ⟨fun f => u (f ▸ s),fun f => o (f ▸ s)⟩
  refine m.stop (t.three m.toTops (q.to.under m.toTops _)
    (q.to.off m.toTops x.row w _) (fun k => o ⟨x,q.to.target,k.2.1⟩)
    (fun k => u ⟨x,q.to.source,k.2.1⟩) (q.to.free m.toTops) ?_ ?_)
  · intro P Y i j l
    have e := q.to.dest m.toTops i.target.row i.arrow
    exact (h Y).2 ⟨q.flip,j,w,v,(n j).2,(n j).1,(congrArg tip e.symm).trans l.eq⟩
  intro P Y i j l
  have e := q.fro.dest m.toTops i.target.row i.arrow
  exact (h Y).1 ⟨q,j,v,w,(n j).1,(n j).2,(congrArg tip e.symm).trans l.eq⟩

theorem Scarce.moves (m : Scarce R G tip) (q : Loop R G tip V W)
    (x : Node R G A) : ∃ Y, Link R G tip A Y := by
  by_cases v : A = V
  · subst A;exact ⟨W,q.to⟩
  by_cases w : A = W
  · subst A;exact ⟨V,q.fro⟩
  by_contra! n
  obtain ⟨Y,h|h⟩ := m.aside q x v w (n V) (n W) <;> exact n Y h.link

theorem Loop.no_receiver (q : Loop R G tip V W) (m : Tops R G tip)
    (u : Loop R G tip A B) (a : A ≠ V) (b : A ≠ W) :
    ¬Link R G tip A V ∧ ¬Link R G tip A W := by
  constructor
  · intro l
    have e := u.to.dest m l.target.row l.arrow
    subst B
    exact b (u.fro.dest m q.to.target.row q.to.arrow).symm
  intro l
  have e := u.to.dest m l.target.row l.arrow
  subst B
  exact a (u.fro.dest m q.fro.target.row q.fro.arrow).symm

end Sauer.Rigidity
