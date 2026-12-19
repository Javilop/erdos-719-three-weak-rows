import DobDetourFive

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

/-- The four disjoint two-element classes needed for the five-for-four exchange. -/
structure FiveCols (E I O Y' : Finset α) (x y d f h z u : α) : Prop where
  es : E.card ≤ 2
  isz : I.card ≤ 2
  ei : ∀ i, i ∈ E → i ∉ I
  eo : ∀ i, i ∈ E → i ∉ O
  ey : ∀ i, i ∈ E → i ∉ Y'
  io : ∀ i, i ∈ I → i ∉ O
  iy : ∀ i, i ∈ I → i ∉ Y'
  oy : ∀ i, i ∈ O → i ∉ Y'
  xi : x ∈ O
  yi : y ∈ O
  di : d ∈ Y'
  fi : f ∈ Y'
  neq : d ≠ f
  hi : h ∈ I
  zi : z ∈ E
  ui : u ∈ E

theorem FiveCols.apart01 (p : FiveCols E I O Y' x y d f h z u)
    (k : (insert x (insert d E)).card = 4) : ¬Touch (insert x (insert d E)) (insert y (insert f I)) := by
  refine apart_small k (S := {x,y}) card_le_two ?_
  rcases p with ⟨_,_,a,b,c,o,l,m,xi,yi,di,fi,neq,hi,zi,ui⟩
  intro t r
  simp only [mem_inter, mem_insert, mem_singleton] at r ⊢
  grind

theorem FiveCols.apart02 (p : FiveCols E I O Y' x y d f h z u)
    (k : (insert x (insert d E)).card = 4) : ¬Touch (insert x (insert d E)) (insert h (insert f E)) := by
  refine apart_small k (S := E) p.es ?_
  rcases p with ⟨_,_,a,b,c,o,l,m,xi,yi,di,fi,neq,hi,zi,ui⟩
  intro t r
  simp only [mem_inter, mem_insert] at r ⊢
  grind

theorem FiveCols.apart03 (p : FiveCols E I O Y' x y d f h z u)
    (k : (insert x (insert d E)).card = 4) : ¬Touch (insert x (insert d E)) (insert z (insert d I)) := by
  refine apart_small k (S := {z,d}) card_le_two ?_
  rcases p with ⟨_,_,a,b,c,o,l,m,xi,yi,di,fi,neq,hi,zi,ui⟩
  intro t r
  simp only [mem_inter, mem_insert, mem_singleton] at r ⊢
  grind

theorem FiveCols.apart04 (p : FiveCols E I O Y' x y d f h z u)
    (k : (insert x (insert d E)).card = 4) : ¬Touch (insert x (insert d E)) (insert h (insert u O)) := by
  refine apart_small k (S := {x,u}) card_le_two ?_
  rcases p with ⟨_,_,a,b,c,o,l,m,xi,yi,di,fi,neq,hi,zi,ui⟩
  intro t r
  simp only [mem_inter, mem_insert, mem_singleton] at r ⊢
  grind

theorem FiveCols.apart12 (p : FiveCols E I O Y' x y d f h z u)
    (k : (insert y (insert f I)).card = 4) : ¬Touch (insert y (insert f I)) (insert h (insert f E)) := by
  refine apart_small k (S := {h,f}) card_le_two ?_
  rcases p with ⟨_,_,a,b,c,o,l,m,xi,yi,di,fi,neq,hi,zi,ui⟩
  intro t r
  simp only [mem_inter, mem_insert, mem_singleton] at r ⊢
  grind

theorem FiveCols.apart13 (p : FiveCols E I O Y' x y d f h z u)
    (k : (insert y (insert f I)).card = 4) : ¬Touch (insert y (insert f I)) (insert z (insert d I)) := by
  refine apart_small k (S := I) p.isz ?_
  rcases p with ⟨_,_,a,b,c,o,l,m,xi,yi,di,fi,neq,hi,zi,ui⟩
  intro t r
  simp only [mem_inter, mem_insert] at r ⊢
  grind

theorem FiveCols.apart14 (p : FiveCols E I O Y' x y d f h z u)
    (k : (insert y (insert f I)).card = 4) : ¬Touch (insert y (insert f I)) (insert h (insert u O)) := by
  refine apart_small k (S := {h,y}) card_le_two ?_
  rcases p with ⟨_,_,a,b,c,o,l,m,xi,yi,di,fi,neq,hi,zi,ui⟩
  intro t r
  simp only [mem_inter, mem_insert, mem_singleton] at r ⊢
  grind

theorem FiveCols.apart23 (p : FiveCols E I O Y' x y d f h z u)
    (k : (insert h (insert f E)).card = 4) : ¬Touch (insert h (insert f E)) (insert z (insert d I)) := by
  refine apart_small k (S := {h,z}) card_le_two ?_
  rcases p with ⟨_,_,a,b,c,o,l,m,xi,yi,di,fi,neq,hi,zi,ui⟩
  intro t r
  simp only [mem_inter, mem_insert, mem_singleton] at r ⊢
  grind

theorem FiveCols.apart24 (p : FiveCols E I O Y' x y d f h z u)
    (k : (insert h (insert f E)).card = 4) : ¬Touch (insert h (insert f E)) (insert h (insert u O)) := by
  refine apart_small k (S := {h,u}) card_le_two ?_
  rcases p with ⟨_,_,a,b,c,o,l,m,xi,yi,di,fi,neq,hi,zi,ui⟩
  intro t r
  simp only [mem_inter, mem_insert, mem_singleton] at r ⊢
  grind

theorem FiveCols.apart34 (p : FiveCols E I O Y' x y d f h z u)
    (k : (insert z (insert d I)).card = 4) : ¬Touch (insert z (insert d I)) (insert h (insert u O)) := by
  refine apart_small k (S := {h,u}) card_le_two ?_
  rcases p with ⟨_,_,a,b,c,o,l,m,xi,yi,di,fi,neq,hi,zi,ui⟩
  intro t r
  simp only [mem_inter, mem_insert, mem_singleton] at r ⊢
  grind

end Sauer.Rigidity
