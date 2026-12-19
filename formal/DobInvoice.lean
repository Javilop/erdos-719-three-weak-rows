import DobRoot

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

structure Tickets (D G : Family α) (tip : Finset α → α)
    (bill : Finset α → Family α) (C : Family α) : Prop where
  unif : Uniform 3 C
  bound : C.card ≤ 3 * D.card
  inside : Inside D G tip C
  demands : ∀ V ∈ D, bill V ⊆ C

variable {bill : Finset α → Family α}

theorem Tops.tickets (m : Tops R G tip) (z : D ⊆ R)
    (b : ∀ U ∈ D, Prescribed (insert (tip U) U) (bill U)) :
    ∃ C, Tickets D G tip bill C := by
  choose! parts c k h q using fun U (i : U ∈ D) =>
    prescribed_all (m.toData.size (z i)) (m.top _ (z i)).out (b _ i)
  refine ⟨_,bundle_uniform c,?_,?_,fun _ i => (k _ i).trans (bundle_sub parts i)⟩
  · have f := bundle_cost (charge := fun _ => 0) q
    simpa using f
  intro V i T j l
  exact (h _ i T (m.uniform _ j) l).mono (bundle_sub parts i)

def defaultBill (U V : Finset α) := wants U V (fun _ => True)

theorem Tops.defaults (m : Tops R G tip) (U : Finset α) (z : D ⊆ R) :
    ∃ C, Tickets D G tip (defaultBill U) C :=
  m.tickets z (fun _ i => (wants_two (m.toData.size (z i)) _).up (subset_insert _ _))

theorem Residue.covered (a : Residue M F U R G)
    (s : Selected M F U d) (c : Uniform 3 C) (k : C.card ≤ 3 * R.card) (g : Covers G C)
    (b : ∀ V ∈ R, defaultBill U V ⊆ C) : Saves M F 2 := by
  refine a.invoice s c k g ?_
  rintro T t i x o _ ⟨V,j,u⟩
  exact (a.joint j t u o).paid (b _ j) True.intro

def AllTops (R G : Family α) (tip : Finset α → α) : Prop :=
  ∀ T ∈ G, ∃ V ∈ R, T ⊆ insert (tip V) V

theorem Residue.all_tops (a : Residue M F U R G)
    (m : Tops R G tip) (b : AllTops R G tip) : Saves M F 2 := by
  obtain ⟨d,s⟩ := a.selected
  obtain ⟨C,c⟩ := m.defaults U (Subset.refl R)
  refine a.covered s c.unif c.bound ?_ c.demands
  intro T t
  obtain ⟨V,i,v⟩ := b _ t
  exact c.inside _ i _ t v

/-- Only one label at V has been redirected, to the full price paid at W. -/
theorem Residue.redirect (a : Residue M F U R G) (s : Selected M F U d)
    (j : W ∈ R) (n : W ≠ V) (b : (U ∩ W).card = 2)
    (e : x ∈ W \ U) (l : U ∩ W ⊆ insert d (U ∩ V))
    (c : Uniform 3 C) (k : C.card ≤ 3 * R.card) (g : Covers G C)
    (p : wants U V (· ≠ x) ⊆ C)
    (z : ∀ Z ∈ R, Z ≠ V → defaultBill U Z ⊆ C) : Saves M F 2 := by
  refine a.invoice s c k g ?_
  rintro T t i y o f ⟨L,h,u⟩
  have v := a.joint h t u o
  by_cases q : L = V
  · subst L
    by_cases w : y = x
    · subst y
      refine ⟨_,z _ j n (want.mpr ⟨b,x,e,True.intro,rfl⟩),insert_subset o.fresh ?_⟩
      intro r r₀
      rcases mem_insert.mp (l r₀) with rfl|r₁
      · exact o.mem.mpr (.inr ⟨f.symm,s.1⟩)
      exact v.face (mem_insert_of_mem r₁)
    exact v.paid p w
  exact v.paid (z _ h q) True.intro

end Sauer.Rigidity
