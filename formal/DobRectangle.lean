import DobInvoice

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

/-- V and W are the two distinguished rows. A,B are their marked pairs,
E is their common unmarked pair and h is their common tip. -/
structure Rect (R G : Family α) (tip : Finset α → α)
    (V W E A B : Finset α) (h : α) : Prop extends Tops R G tip where
  left : V ∈ R
  right : W ∈ R
  distinct : V ≠ W
  vx : V = E ∪ A
  wx : W = E ∪ B
  va : marks R G V = A
  wb : marks R G W = B
  vh : tip V = h
  wh : tip W = h
  es : E.card = 2
  asize : A.card = 2
  bsize : B.card = 2
  ea : Disjoint E A
  eb : Disjoint E B
  ab : Disjoint A B
  ext : ∀ T ∈ G, (∃ L ∈ R, T ⊆ insert (tip L) L) ∨ ∃ a ∈ A, ∃ b ∈ B, T = insert a (insert b E)

theorem Rect.flip (p : Rect R G tip V W E A B h) : Rect R G tip W V E B A h := by
  refine ⟨p.toTops,p.right,p.left,p.distinct.symm,p.wx,p.vx,p.wb,p.va,p.wh,p.vh,
    p.es,p.bsize,p.asize,p.eb,p.ea,p.ab.symm,?_⟩
  intro T t
  rcases p.ext _ t with k|⟨a,i,b,j,rfl⟩
  · exact .inl k
  exact .inr ⟨b,j,a,i,insert_comm _ _ _⟩

end Sauer.Rigidity
