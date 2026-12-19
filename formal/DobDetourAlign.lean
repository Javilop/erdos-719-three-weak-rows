import DobDetourLoop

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

structure Aligned (R G : Family α) (tip : Finset α → α) (V W A B : Finset α) :
    Prop extends Parallel R G tip V W A B where
  left_eq : tip V = tip A
  right_eq : tip W = tip B

theorem Parallel.unordered (q : Parallel R G tip V W A B) (m : Scarce R G tip) :
    tip V = tip A ∨ tip W = tip A := by
  obtain ⟨i,j⟩ := q.first.no_receiver m.toTops q.second.flip q.bv q.bw
  obtain ⟨Y,f|f⟩ := m.aside q.first q.second.to.target q.bv q.bw i j
  · exact .inl (f.eq.trans (congrArg tip (q.second.fro.dest m.toTops f.link.target.row f.link.arrow)))
  exact .inr (f.eq.trans (congrArg tip (q.second.fro.dest m.toTops f.link.target.row f.link.arrow)))

theorem Parallel.align (q : Parallel R G tip V W A B) (m : Scarce R G tip) :
    Aligned R G tip V W A B ∨ Aligned R G tip V W B A := by
  have n := q.second.to.far m.toTops
  rcases q.unordered m with f|f
  · exact .inl ⟨q,f,(q.right.unordered m).resolve_left (fun g => n (f.symm.trans g))⟩
  exact .inr ⟨q.right,(q.right.unordered m).resolve_right (fun g => n (f.symm.trans g)),f⟩

theorem Aligned.flip (q : Aligned R G tip V W A B) : Aligned R G tip W V B A :=
  ⟨q.toParallel.left.right,q.right_eq,q.left_eq⟩

theorem Aligned.swap (q : Aligned R G tip V W A B) : Aligned R G tip A B V W :=
  ⟨q.toParallel.swap,q.left_eq.symm,q.right_eq.symm⟩

theorem Aligned.aside (q : Aligned R G tip V W A B) : Aside R G tip V W B A :=
  ⟨q.first,q.second.fro,q.bv,q.bw,q.av,q.aw,q.left_eq⟩

theorem Aligned.unique (q : Aligned R G tip V W A B) (m : Scarce R G tip)
    (u : Link R G tip S V) : S = W := by
  by_contra x
  have a : S ≠ A := by
    rintro rfl
    exact q.bv (u.dest m.toTops q.second.to.target.row q.second.to.arrow)
  have f : Triad R G W A S :=
    ⟨q.first.to.target,q.second.to.source,u.source,q.aw.symm,(fun e => x e.symm),a.symm⟩
  have ne : tip V ≠ tip B := fun h => q.first.to.far m.toTops (h.trans q.right_eq.symm)
  refine m.stop (f.three m.toTops ?_ (q.first.fro.off m.toTops u.source.row (u.diff m.toTops) _)
    (q.first.fro.off m.toTops q.second.to.source.row q.av _)
    (q.second.to.off m.toTops q.first.to.target.row q.bw.symm _) ?_ ?_ ?_)
  · intro P i v _ _
    exact q.bv ((q.second.to.dest m.toTops i v.2.1).symm.trans (q.first.fro.dest m.toTops i v.1))
  · intro X Y k l r
    have d := q.first.fro.dest m.toTops k.target.row k.arrow
    have e := q.second.to.dest m.toTops l.target.row l.arrow
    exact ne ((congrArg tip d.symm).trans (r.eq.trans (congrArg tip e)))
  · intro X Y k l r
    exact r.distinct ((q.first.fro.dest m.toTops k.target.row k.arrow).trans
      (u.dest m.toTops l.target.row l.arrow).symm)
  apply ConflictFree.swap
  intro X Y k l r
  have d := u.dest m.toTops k.target.row k.arrow
  have e := q.second.to.dest m.toTops l.target.row l.arrow
  exact ne ((congrArg tip d.symm).trans (r.eq.trans (congrArg tip e)))

end Sauer.Rigidity
