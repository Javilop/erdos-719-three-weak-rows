import DobNext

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

theorem middle_not_dual (r : Middle R G V) (b : Dual R G V) : False := by
  unfold Middle at r;unfold Dual at b;omega

theorem Tops.extra_middle (m : Tops R G tip) (s : Transfer R G tip D)
    (i : L' ∈ R) (u : Middle R G L')
    (n : ∀ X ∈ D, ¬Arrow R G tip X L') : Saves R G (D.card + 1) := by
  have y : L' ∉ D := fun j => middle_not_dual u (s.dual _ j)
  have f : requests R G tip D L' = ∅ := by
    by_contra e
    obtain ⟨S,h⟩ := nonempty_iff_ne_empty.mpr e
    obtain ⟨X,z,k,_⟩ := requested.mp h
    exact n _ z k
  have buy (U) (j : U ∈ R) :
      ∃ C, LocalPurchase R G tip U (requests R G tip D U) C ∧
        C.card + fee (insert L' D) U ≤ 3 ∧ (U ∉ D → Honest G tip U C) := by
    by_cases v : U = L'
    · subst U
      obtain ⟨C,c,q,k⟩ := m.middle i u
      rw [f]
      exact ⟨C,⟨c,empty_subset _,fun _ b => (middle_not_dual u b).elim,
        fun _ t j => .inl (q _ t j)⟩,by simp [fee];omega,fun _ => q⟩
    obtain ⟨C,c,k,l⟩ := m.purchase s j
    refine ⟨C,c,?_,fun a _ r w => l a _ (m.uniform _ r) w⟩
    simpa [fee,v] using k
  choose! parts p c k using buy
  have a := bundle_cost c
  rw [fee_total (insert_subset i s.rows),card_insert_of_notMem y] at a
  refine ⟨_,bundle_uniform (parts := parts) (fun _ i => (p _ i).uniform),?_,a⟩
  apply m.paid _ (s.separation p)
  intro U j T t q
  by_cases d : U ∈ D
  · rcases (p _ j).pays _ t q with v|x
    · exact v.mono (bundle_sub parts j)
    exact m.delivery j d p x
  exact (k _ j d _ t q).mono (bundle_sub parts j)

theorem Scarce.no_middle (m : Scarce R G tip) (q : Loop R G tip V W)
    (j : S ∈ R) (k : Middle R G S) : False := by
  have p := m.toTops.cascade q.to.source.row q.to.target.row q.to.source.dual q.to.target.dual q.to.arrow
  have h : ∀ X ∈ ({V,W} : Family α), ¬Arrow R G tip X S := by
    intro X i a
    rcases mem_insert.mp i with rfl|e
    · exact middle_not_dual k ((q.to.dest m.toTops j a).symm ▸ q.to.target.dual)
    obtain rfl := mem_singleton.mp e
    exact middle_not_dual k ((q.fro.dest m.toTops j a).symm ▸ q.fro.target.dual)
  have v := m.toTops.extra_middle p j k h
  rw [card_pair (q.to.diff m.toTops)] at v
  exact m.stop v

end Sauer.Rigidity
