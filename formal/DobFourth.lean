import DobJourney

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

structure FullPrice (R G : Family α) (tip : Finset α → α) (D : Family α) (S V : Finset α)
    (X : Family α) : Prop where
  unif : Uniform 3 X
  cost : X.card + fee D V ≤ 3 + fee {S} V
  labels : Dual R G V → Spent R G V X
  rich : V = S → kept S ∅ ⊆ X
  honest : ∀ T ∈ G, T ⊆ insert (tip V) V → Pays X T ∨ (V ∈ D ∧ Extra R G tip V T)

theorem Tops.full_price (m : Tops R G tip) (b : Senders R G D)
    (y : S ∉ D) (v : V ∈ R) : ∃ X, FullPrice R G tip D S V X := by
  by_cases f : V ∈ D
  · have n : V ≠ S := fun k => y (k ▸ f)
    obtain ⟨C,c,k⟩ := m.sender v (b.dual _ f) (no_requests _) (by simp)
    exact ⟨C,c.uniform,by simp [fee,f,n];omega,c.keeps rfl,fun x => (n x).elim,
      fun T t l => (c.pays _ t l).imp_right (fun h => ⟨f,h⟩)⟩
  by_cases e : V = S
  · subst V
    obtain ⟨c,o,k⟩ := full m.maximum m.uniform v
    refine ⟨_,c,by simpa [fee,y] using k,?_,fun _ => Subset.rfl,?_⟩
    · exact fun _ _ i => mem_image_of_mem _ (mem_sdiff.mpr ⟨mark_sub i,notMem_empty _⟩)
    intro T t u
    left
    rcases m.in_top v t u with rfl|⟨d,x⟩
    · exact o.1
    exact through x (mem_sdiff.mpr ⟨x.hole,notMem_empty _⟩)
  obtain ⟨C,c,k,z⟩ := m.receiver v (no_requests _)
  exact ⟨C,c.uniform,by simpa [fee,f,e] using k,c.keeps rfl,fun w => (e w).elim,
    fun _ i s => .inl (z _ (m.uniform _ i) s)⟩

theorem four_three (s : S.card = 4) (q : T.card = 3) (f : T ⊆ S) :
    ∃ d ∈ S, S.erase d = T := by
  obtain ⟨d,k,g⟩ : ∃ d ∈ S, d ∉ T := by
    by_contra! h
    have := card_le_card (show S ⊆ T from fun _ i => h _ i);omega
  exact ⟨d,k,(eq_of_subset_of_card_le
    (show T ⊆ S.erase d from fun _ j => mem_erase.mpr ⟨fun e => g (e ▸ j),f j⟩)
    (by rw [card_erase_of_mem k,s,q])).symm⟩

theorem Tops.one_target (m : Tops R G tip) (b : Senders R G D)
    (i : S ∈ R) (y : S ∉ D) (n : 4 ≤ D.card)
    (t : ∀ V ∈ D, ∀ P ∈ R, Arrow R G tip V P → P = S) : Saves R G 3 := by
  choose! parts c using fun V (j : V ∈ R) => m.full_price b y j
  have lab (V) (j : V ∈ R) (d : Dual R G V) :
      Spent R G V (R.biUnion parts) := fun _ h => bundle_sub parts j ((c _ j).labels d _ h)
  refine ⟨_,bundle_uniform (parts := parts) (fun _ j => (c _ j).unif),
    m.paid ?_ (fun _ j _ _ d _ h _ _ => (h (lab _ j d)).elim),?_⟩
  · intro V j T u f
    rcases (c V j).honest T u f with q|⟨z,x⟩
    · exact q.mono (bundle_sub parts j)
    obtain ⟨P,l,w⟩ := m.open_arrow j x
    obtain rfl := t _ z _ l w
    have card := m.proposal_card j (b.dual _ z)
    obtain ⟨d,k,e⟩ := four_three (m.toData.size i) card w.2
    exact ⟨proposal R G tip V,bundle_sub parts i ((c _ i).rich rfl
      (mem_image.mpr ⟨d,mem_sdiff.mpr ⟨k,notMem_empty _⟩,e⟩)),proposed x⟩
  have u := sum_le_sum (fun V (j : V ∈ R) => (c _ j).cost)
  rw [sum_add_distrib,fee_total b.rows,sum_add_distrib,fee_total (singleton_subset_iff.mpr i),
    sum_const,smul_eq_mul,card_singleton,mul_comm R.card] at u
  have v : (R.biUnion parts).card ≤ ∑ V ∈ R, (parts V).card := card_biUnion_le
  omega

end Sauer.Rigidity
