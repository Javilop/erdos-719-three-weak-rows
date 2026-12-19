import DobPagesMeet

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

/-- A book shelf D and the remaining ordinary rows. -/
structure Shelves (R G D : Family α) (tip : Finset α → α) : Prop extends Data R G where
  rows : D ⊆ R
  rest : ∀ U ∈ R \ D, Ordinary R G tip U

/-- At each ordinary row buy its top. Buy every book base and pay for
    every simultaneous contact with any two distinct books. -/
structure Receipts (R G D : Family α) (tip : Finset α → α) (C : Family α) :
    Prop extends Shelves R G D tip where
  bases : ∀ U ∈ D, ListedBase R G U C
  tops : ∀ U ∈ R \ D, Honest G tip U C
  common : ∀ U ∈ D, ∀ V ∈ D, U ≠ V → ∀ T ∈ G, Touch U T → Touch V T → Pays C T

structure Lost (R G D : Family α) (tip : Finset α → α) (C : Family α)
    (T : Finset α) : Prop extends Receipts R G D tip C where
  claim : T ∈ G
  fail : ¬Pays C T

theorem Lost.off (m : Lost R G D tip C T) : T ∉ R := by
  intro i
  apply m.fail
  by_cases v : T ∈ D
  · exact (m.bases _ v).covers
  exact m.tops _ (mem_sdiff.mpr ⟨i,v⟩) _ m.claim (subset_insert _ _)

theorem Lost.one (m : Lost R G D tip C T) (i : U ∈ D) (j : V ∈ D)
    (a : U ∈ contacts R T) (b : V ∈ contacts R T) : U = V :=
  Classical.byContradiction fun e => m.fail (m.common _ i _ j e _ m.claim
    (in_contact.mp a).2 (in_contact.mp b).2)

theorem Lost.toprow (m : Lost R G D tip C T) (i : U ∈ contacts R T) (u : U ∉ D) :
    Ordinary R G tip U :=
  m.rest _ (mem_sdiff.mpr ⟨(in_contact.mp i).1,u⟩)

theorem Lost.coordinates (m : Lost R G D tip C T) (i : U ∈ contacts R T) (u : U ∉ D) :
    ∃ a x, Owner U T a x ∧ x ≠ tip U := by
  obtain ⟨j,h⟩ := in_contact.mp i
  obtain ⟨a,x,k⟩ := m.toData.outside j m.claim m.off h
  refine ⟨a,x,k,?_⟩
  rintro rfl
  exact m.fail (m.tops _ (mem_sdiff.mpr ⟨j,u⟩) _ m.claim (by
    rw [k.eq];exact insert_subset (mem_insert_self _ _) ((erase_subset _ _).trans (subset_insert _ _))))

theorem Lost.option (m : Lost R G D tip C T) (i : U ∈ contacts R T) :
    Single R G T U := by
  by_cases k : U ∈ D
  · exact (m.bases _ k).single m.toData m.claim m.off (in_contact.mp i).2 m.fail
  obtain ⟨_,_,o,e⟩ := m.coordinates i k
  exact (m.toprow i k).one_option o e

theorem Lost.exposed (m : Lost R G D tip C T) (i : U ∈ contacts R T) (u : U ∉ D)
    (v : ¬Two R G T U) : Dual R G U ∧ ¬Spent R G U C ∧
      ∀ V ∈ contacts R T, tip U ∉ V := by
  obtain ⟨_,_,o,e⟩ := m.coordinates i u
  have a := m.toprow i u
  have g := a.low o e v
  exact ⟨g.1,fun h => m.fail ⟨_,h _ g.2,by rw [o.eq];exact subset_insert _ _⟩,
    fun _ j => a.blind o e v m.claim m.off j⟩

end Sauer.Rigidity
