import DobTriad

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

structure Scarce (R G : Family α) (tip : Finset α → α) : Prop extends Tops R G tip where
  stop : ¬Saves R G 3

structure Loop (R G : Family α) (tip : Finset α → α) (V W : Finset α) : Prop where
  «to» : Link R G tip V W
  fro : Link R G tip W V

theorem Loop.flip (p : Loop R G tip V W) : Loop R G tip W V := ⟨p.fro,p.to⟩

theorem Link.free (p : Link R G tip V W) (m : Tops R G tip) :
    ConflictFree R G tip V W := by
  intro X Y q r s
  obtain rfl := p.dest m q.target.row q.arrow
  exact r.far m s.eq

theorem Link.under (p : Link R G tip V W) (m : Tops R G tip) (S : Finset α) :
    UnderControl R G tip V W S := by
  intro P j f _ _
  have e := p.dest m j f.1
  subst P
  exact m.no_loop p.target.row f.2.1

theorem Link.off (p : Link R G tip V W) (m : Tops R G tip) (i : A ∈ R) (n : A ≠ W)
    (L : Finset α) : ¬Costly R G tip V L A :=
  fun k => n (p.dest m i k.1)

theorem Scarce.path (m : Scarce R G tip) (s : Link R G tip V W) (r : Link R G tip W S)
    (q : ¬Link R G tip S W) : ∃ L, Link R G tip S L ∧ Peers R G tip W L := by
  have n : V ≠ S := fun k => q (k ▸ s)
  have f : Triad R G V W S :=
    ⟨s.source,s.target,r.target,s.diff m.toTops,n,r.diff m.toTops⟩
  by_contra! h
  refine m.stop (f.three m.toTops (s.under m.toTops S)
    (s.off m.toTops r.target.row (r.diff m.toTops).symm W) ?_
    (r.off m.toTops s.source.row n S) (s.free m.toTops) ?_ (r.free m.toTops))
  · exact fun g => q ⟨r.target,r.source,g.2.1⟩
  intro P L j k a
  obtain rfl := s.dest m.toTops j.target.row j.arrow
  exact h _ k a

/-- A directed path of two steps terminates on a two-cycle. -/
theorem Scarce.ends (m : Scarce R G tip) (s : Link R G tip V W) (r : Link R G tip W S) :
    ∃ L, Loop R G tip S L := by
  by_cases f : Link R G tip S W
  · exact ⟨W,f,r⟩
  obtain ⟨L,h,k⟩ := m.path s r f
  have y : tip L ∈ S := k.eq ▸ r.arrow.fresh
  refine ⟨L,h,h.reverse m.toTops y ?_⟩
  by_contra e
  have q : ∀ X, ¬Link R G tip L X := fun _ n => e n.arrow.1
  obtain ⟨X,l,_⟩ := m.path r h (q S)
  exact q X l

structure Sink (R G : Family α) (tip : Finset α → α) (V : Finset α) :
    Prop extends Node R G V where
  clear : ∀ W, ¬Link R G tip V W

theorem Sink.free (s : Sink R G tip A) (B : Finset α) : ConflictFree R G tip A B :=
  fun {_ _} i _ _ => s.clear _ i

theorem Sink.miss (s : Sink R G tip A) (u : Node R G S) (B : Finset α) :
    ¬Costly R G tip A B S := fun k => s.clear S ⟨s.toNode,u,k.1⟩

theorem Scarce.sink (m : Scarce R G tip) (s : Link R G tip A B)
    (u : Sink R G tip B) (v : Sink R G tip S) : B = S := by
  by_contra d
  have n : A ≠ S := fun e => v.clear _ (e ▸ s)
  have t : Triad R G A B S := ⟨s.source,s.target,v.toNode,s.diff m.toTops,n,d⟩
  exact m.stop (t.three m.toTops (s.under m.toTops S) (s.off m.toTops v.row (fun e => d e.symm) B)
    (fun k => v.miss s.target A k.swap) (u.miss s.source S) (ConflictFree.swap (u.free A)) (ConflictFree.swap (v.free A)) (u.free S))

theorem Scarce.concentrate (m : Scarce R G tip) (u : Triad R G A B S)
    (v : Sink R G tip A) (w : Sink R G tip B) (j : Sink R G tip S) :
    ∃ P ∈ R, Costly R G tip A B P ∧ Costly R G tip B S P ∧ Costly R G tip A S P := by
  by_contra! h
  exact m.stop (u.three m.toTops h (v.miss j.toNode B) (v.miss w.toNode S) (w.miss v.toNode S)
    (v.free _) (v.free _) (w.free _))

end Sauer.Rigidity
