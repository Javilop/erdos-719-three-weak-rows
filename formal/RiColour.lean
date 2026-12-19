import OneMixed

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Exchanges
variable {α ι : Type*} [DecidableEq α]

namespace Triples
variable [DecidableEq ι]

variable {M F S C : Family α} {T U V P Q : Finset α} {k r : ℕ}
variable {a b c d e f x y z : α} {A B H : Finset α}

lemma contact_bound4 (m : MaximalSize F M) (sz : Uniform k F) (ft : T ∈ F) (nt : T ∉ M) :
    (contacts M T).card ≤ k := by
  classical
  let I := contacts M T
  have old (i : ↥I) := in_contact.mp i.2
  have oc (i : ↥I) := owner_coords ((sz _ (m.1 (old i).1)).trans (sz _ ft).symm)
    (old i).2 (show i.1 ≠ T from fun e => nt (e ▸ (old i).1))
  choose a x own using oc
  have inj_a : Function.Injective a := by
    intro i j e
    have g : Owner T j.1 (a i) (x j) := by rw [e];exact own j
    exact Subtype.ext (m.2.1 _ (old i).1 _ (old j).1 ((own i).hole_inj g))
  have sub : I.attach.image a ⊆ T := image_subset_iff.mpr (fun i _ => (own i).hole)
  simpa only [card_image_of_injective _ inj_a,card_attach,sz _ ft] using card_le_card sub

/-- Partition the owners by any feature that separates option lists. -/
theorem by_colour {β : Type*} (m : MaximalSize F M) (sz : Uniform 4 F)
    (ft : T ∈ F) (nt : T ∉ M) (col : Finset α → β)
    (opt : ∀ U ∈ contacts M T, Single M F T U)
    (link : ∀ U ∈ contacts M T, ∀ V ∈ contacts M T, U ≠ V →
      ∀ P, Private M F U P → ¬Touch P T →
      ∀ Q, Private M F V Q → ¬Touch Q T → Touch P Q → col U = col V)
    (uniq : ∀ U ∈ contacts M T, ∀ V ∈ contacts M T, ¬Two M F T U →
      ¬Two M F T V → col U = col V → U = V) : False := by
  classical
  let I := contacts M T
  let G (b : β) := I.filter fun U => col U = b
  have sub (b) : G b ⊆ I := filter_subset _ _
  have small := contact_bound4 m sz ft nt
  have part (b : β) := simultaneous4 m sz ft nt (sub b)
    ((card_le_card (sub b)).trans small) (fun U u => opt _ (sub b u))
    (fun U u V v p q => uniq _ (sub b u) _ (sub b v) p q
      ((mem_filter.mp u).2.trans (mem_filter.mp v).2.symm))
  choose f hf sep using part
  have here (i : ↥I) : i.1 ∈ G (col i.1) := mem_filter.mpr ⟨i.2,rfl⟩
  let P (i : ↥I) := f (col i.1) ⟨i.1,here i⟩
  have choice (i : ↥I) : Private M F i.1 (P i) ∧ ¬Touch (P i) T :=
    hf _ ⟨i.1,here i⟩
  apply replace_contacts m ft P (fun i => (choice i).1) (fun i => (choice i).2)
  intro i j ij clash
  have diff : i.1 ≠ j.1 := fun e => ij (Subtype.ext e)
  have e := link i.1 i.2 j.1 j.2 diff _ (choice i).1 (choice i).2
    _ (choice j).1 (choice j).2 clash
  have same (b c : β) (h : b = c) (u : i.1 ∈ G b) (v : j.1 ∈ G c) :
      ¬Touch (f b ⟨i.1,u⟩) (f c ⟨j.1,v⟩) := by
    subst c
    exact sep b _ _ (fun eq => diff (congrArg (fun w : ↥(G b) => w.1) eq))
  exact same _ _ e (here i) (here j) clash

end Triples

end Sauer.Exchanges
