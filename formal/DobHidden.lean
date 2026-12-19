import DobPackDone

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

def Hidden (R G : Family α) (tip : Finset α → α) (T : Finset α) : Prop :=
  T ∈ G ∧ ∀ V ∈ R, ¬T ⊆ insert (tip V) V

theorem Hidden.notin (z : Hidden R G tip T) : T ∉ R :=
  fun i => z.2 _ i (subset_insert _ _)

theorem Hidden.tag (z : Hidden R G tip T) : Inside R G tip (G.erase T) := by
  intro V i P j b
  exact ⟨P,mem_erase.mpr ⟨fun q => z.2 _ i (q ▸ b),j⟩,Subset.rfl⟩

theorem Hidden.out (z : Hidden R G tip T) (m : Data R G) : ¬Pays (G.erase T) T := by
  rintro ⟨Y,i,l⟩
  have b := mem_erase.mp i
  exact b.1 (eq_of_subset_of_card_le l (by rw [m.uniform _ b.2,m.uniform _ z.1]))

def Compatible (M F D : Family α) (T : Finset α) : Prop :=
  ∃ f : ↥D → Finset α, (∀ i, Private M F i.1 (f i) ∧ ¬Touch (f i) T) ∧
    ∀ i j, i ≠ j → ¬ Touch (f i) (f j)

theorem Hidden.conflict (z : Hidden M F tip T) (m : Tops M F tip) :
    ∃ c : Option α, ¬Compatible M F (classAt M F tip T c) T := by
  by_contra! h
  let G := classAt M F tip T
  have choices (c : Option α) : ∃ f : ↥(G c) → Finset α,
      (∀ i, Private M F i.1 (f i) ∧ ¬Touch (f i) T) ∧
      ∀ i j, i ≠ j → ¬ Touch (f i) (f j) := h c
  choose f p q using choices
  let R := contacts M T
  let w (i : ↥R) := code M F tip T i.1
  let j (i : ↥R) : ↥(G (w i)) := ⟨i.1,on_class.mpr ⟨i.property,rfl⟩⟩
  let v (i : ↥R) := f (w i) (j i)
  have old (i : ↥R) : Private M F i.1 (v i) ∧ ¬Touch (v i) T := p _ (j i)
  apply replace_contacts m.maximum z.1 v (fun i => (old i).1) (fun i => (old i).2)
  intro x y n e
  have d : x.1 ≠ y.1 := fun k => n (Subtype.ext k)
  have eq : w x = w y :=
    m.class_clash z.1 z.notin z.tag (z.out m.toData) x.property y.property d
      (old x).1 (old x).2 (old y).1 (old y).2 e
  have y0 : y.1 ∈ G (w x) := eq.symm ▸ (j y).property
  have move (i : ↥R) (c : Option α) (a : w i = c) (u : i.1 ∈ G c) :
      v i = f c ⟨i.1,u⟩ := by subst c;rfl
  rw [move y _ eq.symm y0] at e
  exact q (w x) (j x) ⟨y.1,y0⟩ (fun u => d (congrArg (fun r : ↥(G (w x)) => r.1) u)) e

theorem Hidden.two (z : Hidden M F tip T) (m : Tops M F tip) :
    ∃ h V W, V ∈ classAt M F tip T (.some h) ∧ W ∈ classAt M F tip T (.some h) ∧
      ¬Two M F T V ∧ ¬Two M F T W ∧ V ≠ W ∧
      ¬Compatible M F (classAt M F tip T (.some h)) T := by
  obtain ⟨c,k⟩ := z.conflict m
  have j : classAt M F tip T c ⊆ contacts M T := fun _ h => (on_class.mp h).1
  by_contra! n
  refine k (simultaneous4 m.maximum m.uniform z.1 z.notin j
    ((card_le_card j).trans (m.toData.contacts_le z.1 z.notin)) ?_ ?_)
  · intro U i
    obtain ⟨_,_,o,e⟩ := m.external (j i) z.1 z.notin z.tag (z.out m.toData)
    exact m.one_option (in_contact.mp (j i)).1 o e
  intro V i W l p q
  have e := (listed_code (j i) p tip).symm.trans (on_class.mp i).2
  subst c
  exact Classical.byContradiction fun d => k (n _ _ _ i l p q d)

end Sauer.Rigidity
