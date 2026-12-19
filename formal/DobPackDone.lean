import DobPackApart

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

/-- Four for three. The private top member is V-a+h.
The two absent points a,b separate the corner from both demands. -/
theorem Flat.expand (p : Flat R G tip U V W E A B h)
    (g : Residue M F U R G) (s : Selected M F U d) (dA : d ∈ A)
    (y : ¬ Saves M F 2) : False := by
  obtain ⟨x,k⟩ := card_pos.mp (show 0 < E.card by rw [p.es];decide)
  obtain ⟨b,v,_,Q,q,qx,qi⟩ := p.force g y s k
  obtain ⟨a,u,t,ti⟩ := p.column g y v
  obtain ⟨z,f,P,r,rz,ri⟩ := p.opposite g y u k dA s
  obtain ⟨O,l,o⟩ := (p.toTops.top V p.left).get (p.va.symm ▸ u)
  rw [p.vh] at o
  have oi : Isolated (others R V W) O :=
    ⟨fun _ i j => (other.mp i).2.1 (l.only _ (other.mp i).1 j)⟩
  have k₁ := p.uniform _ t
  have n : a ≠ b := fun e => disjoint_left.mp p.ab u (e.symm ▸ v)
  exact g.replace_three p.toRect (g.keep.mp t).1 r q (g.keep.mp l.mem).1 ti ri qi oi
    (p.corner_ask rz k₁ rfl) (p.corner_ask qx k₁ (insert_comm _ _ _))
    (p.corner_top o v k₁ rfl) (apart rz qx n f)
    (p.small o u rz (g.uniform _ r)) (p.small o u qx (g.uniform _ q))

theorem Flat.done (p : Flat R G tip U V W E A B h)
    (g : Residue M F U R G) : Saves M F 2 := by
  obtain ⟨d,s⟩ := g.selected
  have k := s.1
  rw [p.ux,mem_union] at k
  exact Classical.byContradiction fun n => k.elim (fun l => p.expand g s l n)
    (fun r => p.flip.expand g s r n)

/-- Any common unmarked pair accounts for all otherwise uncovered members. -/
theorem Rect.done (p : Rect R G tip V W E A B h)
    (g : Residue M F U R G) : Saves M F 2 := by
  by_cases q : (U ∩ V).card = 2
  · by_cases t : (U ∩ W).card = 2
    · by_cases f : U ∩ E = ∅
      · exact (p.flat g q t f).done g
      by_cases e : (U ∩ E).card = 1
      · obtain ⟨a,u⟩ := card_eq_one.mp e
        exact p.one g q t u
      have l : 0 < (U ∩ E).card := card_pos.mpr (nonempty_iff_ne_empty.mpr f)
      have x : U ∩ E = E := eq_of_subset_of_card_le inter_subset_right (by rw [p.es];omega)
      exact p.easy g (.inr (x ▸ inter_subset_left))
    exact p.flip.easy g (.inl t)
  exact p.easy g (.inl q)

end Sauer.Rigidity
