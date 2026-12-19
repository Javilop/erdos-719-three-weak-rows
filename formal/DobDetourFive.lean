import DobDetourEdge
import DobPackFive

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

theorem Tops.only_arrow (m : Tops M F tip) (i : U ∈ M) (k : Extra M F tip U T)
    (j : V ∈ M) (l : Touch V T) (e : V ≠ U) : Arrow M F tip U V := by
  obtain ⟨t,d,n,o⟩ := k
  have nt := m.toData.off_row i t o
  obtain ⟨b,x,g⟩ := owner_coords ((m.toData.size j).trans (m.uniform _ t).symm)
    l (fun s => nt (s ▸ j))
  refine ⟨⟨T,t,d,n,o⟩,?_⟩
  have neq : b ≠ tip U := by
    rintro rfl
    exact e (m.maximum.2.1 _ j _ i (g.hole_inj (back o)))
  have out : b ∉ marks M F U := by
    intro mb
    obtain ⟨P,p,h⟩ := (m.top _ i).get mb
    apply e (p.only _ j ?_)
    refine touching_face ((m.toData.size j).trans (m.uniform _ p.mem).symm)
      (C := T.erase b) ?_ (by rw [g.eq];exact subset_insert _ _) ?_
    · rw [card_erase_of_mem g.hole,m.uniform _ t,m.toData.size j]
    intro a ha
    simp only [mem_erase,o.mem] at ha
    rw [h.mem]
    grind
  have q : proposal M F tip U ⊆ T := proposed ⟨t,d,n,o⟩
  exact fun a f => g.mem.mpr (.inr ⟨fun h =>
    (mem_insert.mp (show b ∈ proposal M F tip U from h ▸ f)).elim neq out,q f⟩)


def discard (M : Family α) (V W A B : Finset α) := M \ {V,W,A,B}

theorem discard_mem : S ∈ discard M V W A B ↔ S ∈ M ∧ S ≠ V ∧ S ≠ W ∧ S ≠ A ∧ S ≠ B := by
  simp [discard]

theorem discard_count : M.card ≤ (discard M V W A B).card + 4 := by
  let X : Family α := {V,W,A,B}
  have s : M ⊆ discard M V W A B ∪ X := by
    intro S i
    by_cases v : S ∈ X
    · exact mem_union_right _ v
    exact mem_union_left _ (mem_sdiff.mpr ⟨i,v⟩)
  have f : X.card ≤ 4 := (card_insert_le _ _).trans
    (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ card_le_two)))
  exact (card_le_card s).trans ((card_union_le _ _).trans (Nat.add_le_add_left f _))

theorem Isolated.charge (e : Extra R G tip V T) (m : Tops R G tip)
    (q : Link R G tip V W) : Isolated (discard R V W A B) T := by
  constructor
  intro S i u
  obtain ⟨j,l,n,_⟩ := discard_mem.mp i
  exact n (q.dest m j (m.only_arrow q.source.row e j u l))

theorem PrivateDiscard {D : Family α} (e : D ⊆ M) (x : V ∉ D)
    (a : Private M F V T) : Isolated D T :=
  ⟨fun _ i j => x (a.only _ (e i) j ▸ i)⟩

end Sauer.Rigidity
