import DobShelves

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

theorem Lost.need_two (m : Lost R G D tip C T)
    (u : ∀ U ∈ contacts R T, ∀ V ∈ contacts R T, ¬Two R G T U → ¬Two R G T V → U = V) : False :=
  by_colour m.maximum m.uniform m.claim m.off (fun _ => ())
    (fun _ i => m.option i) (fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl)
    (fun U i V j n v _ => u U i V j n v)

theorem Lost.protect (m : Lost R G D tip C T)
    (v : ∀ V ∈ contacts R T, V ∈ D → ¬Two R G T V) (w : ∀ V ∈ contacts R T, h ∉ V)
    (i : U ∈ contacts R T) (j : V ∈ contacts R T) (n : U ≠ V)
    (p : Private R G U P) (o : ¬Touch P T) (q : Private R G V Q) (t : ¬Touch Q T)
    (z : Touch P Q) (s : U ∉ D ∧ tip U = h) : V ∉ D ∧ tip V = h := by
  obtain ⟨l,rfl⟩ := s
  have a := m.toprow i l
  obtain ⟨d,k⟩ := in_contact.mp j
  have f : V ∉ D := fun b => a.shield m.claim m.off (m.bases _ b)
    (in_contact.mp i).2 k d m.fail (v V j b) p o q t (w V j) n z
  exact ⟨f,(a.union_tip (m.toprow j f) m.claim m.off
    (in_contact.mp i).2 k p o q t (w V j) n z).symm⟩

/-- An unpaid member needs two ordinary owners with a single option
    each, even in the presence of a book. -/
theorem Lost.spill (m : Lost R G D tip C T)
    (u : ∀ U ∈ contacts R T, U ∉ D → ∀ V ∈ contacts R T, V ∉ D →
      ¬Two R G T U → ¬Two R G T V → U = V) : False := by
  by_cases a : ∃ U ∈ contacts R T, U ∈ D ∧ ¬Two R G T U
  case neg =>
    exact m.need_two fun U i V j x y =>
      u U i (fun q => a ⟨U,i,q,x⟩) V j (fun q => a ⟨V,j,q,y⟩) x y
  by_cases b : ∃ V ∈ contacts R T, V ∉ D ∧ ¬Two R G T V
  case neg =>
    push Not at b
    exact m.need_two fun U i V j x y => m.one
      (Classical.byContradiction fun t => x (b _ i t))
      (Classical.byContradiction fun t => y (b _ j t)) i j
  obtain ⟨X,x,k,f⟩ := a
  obtain ⟨Y,y,s,g⟩ := b
  have v : ∀ V ∈ contacts R T, V ∈ D → ¬Two R G T V := by
    intro V j d
    rwa [m.one d k j x]
  have w := (m.exposed y s g).2.2
  let col := fun U => U ∉ D ∧ tip U = tip Y
  have on (V) (j : V ∈ contacts R T) (e : ¬Two R G T V) : col V ↔ V ∉ D :=
    ⟨fun h => h.1,fun t => ⟨t,congrArg tip (u V j t Y y s e g)⟩⟩
  refine by_colour m.maximum m.uniform m.claim m.off col (fun _ i => m.option i) ?_ ?_
  · intro U i V j n P p l Q q h r
    exact propext ⟨m.protect v w i j n p l q h r,m.protect v w j i n.symm q h p l r.symm⟩
  intro U i V j l p r
  have e : U ∉ D ↔ V ∉ D := (on U i l).symm.trans ((iff_of_eq r).trans (on V j p))
  by_cases q : U ∈ D
  · exact m.one q (Classical.byContradiction fun a => e.mpr a q) i j
  exact u _ i q _ j (e.mp q) l p

end Sauer.Rigidity
