import DobPlanPrices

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

abbrev remains (R D : Family α) := R \ D
abbrev backroom (G D : Family α) := Rigidity.peel G D

theorem Shelves.remove (p : Shelves R G D tip) :
    Tops (remains R D) (backroom G D) tip := by
  refine ⟨p.toData.peel p.rows,?_,?_⟩
  · intro U u
    rw [peel_marks p.rows u]
    exact (p.rest _ u).many
  intro U u
  have t := (p.rest _ u).top
  refine ⟨t.out,?_⟩
  intro a i
  rw [peel_marks p.rows u] at i
  exact (peel_private p.rows u).mpr (t.atMark a i)

theorem Shelves.dual (p : Shelves R G D tip) (i : U ∈ remains R D)
    (u : Dual (remains R D) (backroom G D) U) : Dual R G U := by
  unfold Dual at u
  rwa [peel_marks p.rows i] at u

theorem Fixed.plain_tail (p : Fixed R G D tip C) (i : U ∈ remains R D)
    (u : Middle (remains R D) (backroom G D) U) : False := by
  apply p.plain i
  unfold Middle at u
  rwa [peel_marks p.rows i] at u

def InBook (R G D : Family α) (tip : Finset α → α) (V : Finset α) :=
  ∀ U ∈ remains R D, Dual R G U → proposal R G tip U ⊆ V

theorem Fixed.in_one (p : Fixed R G {V} tip C) : InBook R G {V} tip V := by
  intro U i x
  obtain ⟨W,j,y⟩ := p.ricochet i x
  exact (mem_singleton.mp j) ▸ y.2

theorem Fixed.unique_base (p : Fixed R G D tip C)
    (i : U ∈ remains R D) (j : V ∈ remains R D)
    (x : Dual (remains R D) (backroom G D) U)
    (y : Dual (remains R D) (backroom G D) V)
    (z : U ≠ V) (q : proposal (remains R D) (backroom G D) tip U =
      proposal (remains R D) (backroom G D) tip V) : False := by
  apply z (p.distinguish i j (p.toShelves.dual i x) (p.toShelves.dual j y) ?_)
  unfold proposal at q
  rwa [peel_marks p.rows i,peel_marks p.rows j] at q

theorem Shelves.inherit (p : Shelves R G D tip) (a : InBook R G D tip V)
    (i : U ∈ remains R D) (x : Dual (remains R D) (backroom G D) U) :
    proposal (remains R D) (backroom G D) tip U ⊆ V := by
  unfold proposal
  rw [peel_marks p.rows i]
  exact a U i (p.dual i x)

theorem Receipts.tail (p : Receipts R G D tip C) (h : AllTops (remains R D) (backroom G D) tip)
    (t : T ∈ G) (l : ¬Pays C T) : ∃ U ∈ D, Touch U T := by
  apply peel_of_neighbour t
  intro i
  obtain ⟨V,j,u⟩ := h _ i
  exact l (p.tops V j T t u)

end Sauer.Rigidity
