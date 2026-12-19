import DobDetourRing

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

theorem Aligned.partner (q : Aligned R G tip V W A B) (m : Scarce R G tip)
    (s : Node R G S) (v : S ≠ V) (w : S ≠ W) :
    (Core R G S = Core R G V ∨ Core R G S = Core R G W) ∧
      Disjoint (marks R G S) (marks R G V) := by
  obtain ⟨L,h⟩ := q.cycles m s
  have a : L ≠ V := by intro e;subst L; exact w (h.flip.unique m.toTops q.first)
  have b : L ≠ W := by intro e;subst L; exact v (h.flip.unique m.toTops q.first.flip)
  have t : Parallel R G tip V W S L := ⟨q.first,h,v,w,a,b⟩
  rcases t.align m with k|k
  · exact ⟨.inl (k.same m).symm,(k.corner m).both.symm⟩
  have d := (k.flip.corner m).both.symm
  rw [← q.first.common m.toTops] at d
  exact ⟨.inr (k.flip.same m).symm,d⟩

theorem Aligned.base (q : Aligned R G tip V W A B) (m : Tops R G tip) :
    Disjoint (Core R G V) (Core R G W) := by
  refine disjoint_left.mpr ?_
  intro i k z
  exact (mem_sdiff.mp k).2 ((q.first.to.pair m).symm ▸
    mem_inter.mpr ⟨(mem_sdiff.mp k).1,(mem_sdiff.mp z).1⟩)

theorem Aligned.no_core (q : Aligned R G tip V W A B) (m : Tops R G tip) :
    Disjoint (marks R G V) (Core R G W) := by
  rw [q.first.common m]
  exact disjoint_left.mpr (fun _ i j => (mem_sdiff.mp j).2 i)

theorem Aligned.hub (q : Aligned R G tip V W A B) (m : Scarce R G tip) :
    Disjoint (marks R G A) (Core R G W) := by
  rw [q.flip.same m]
  exact q.swap.no_core m.toTops

end Sauer.Rigidity
