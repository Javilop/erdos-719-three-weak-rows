import DobFlat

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

structure Isolated (D : Family α) (T : Finset α) : Prop where
  free : ∀ L ∈ D, ¬Touch L T

theorem Residue.three (g : Residue M F U R G) (j : S ∈ R)
    (b : defaultBill U S ⊆ C) (k : A.card = 2) (l : A ⊆ U) (t : A ⊆ H)
    (v : H ⊆ S) (x : H.card = 3) : H ∈ C := by
  have f : A = U ∩ S := eq_of_subset_of_card_le (subset_inter l (t.trans v))
    (by rw [k]; exact g.left j)
  obtain ⟨y,e⟩ : ∃ y ∈ H, y ∉ A := by
    by_contra! h
    have := card_le_card (show H ⊆ A from fun _ i => h _ i)
    omega
  obtain ⟨i,r⟩ := e
  have n : y ∉ U := fun p => r (f.symm ▸ mem_inter.mpr ⟨p,v i⟩)
  apply b
  rw [defaultBill,want,← f]
  exact ⟨k,y,mem_sdiff.mpr ⟨v i,n⟩,True.intro,
    eq_of_subset_of_card_le (insert_subset i t) (by rw [card_insert_of_notMem r,k,x])⟩

theorem Flat.corner_paid (p : Flat R G tip U V W E A B h)
    (g : Residue M F U R G) (u : a ∈ A) (v : b ∈ B)
    (f : T = insert a (insert b E)) (j : L' ∈ others R V W) (r : Touch L' T)
    (c : defaultBill U L' ⊆ C) : Pays C T := by
  obtain ⟨l,i,k⟩ := other.mp j
  obtain ⟨H,z,y,x⟩ := r.common (p.toData.size l)
  have f₁ : a ∈ H := by
    by_contra e
    refine k (p.toData.share l p.right z y ?_)
    intro d q
    have w := x q
    rw [f,mem_insert,mem_insert] at w
    rcases w with rfl|rfl|m
    · exact (e q).elim
    · exact p.flip.tail v
    exact p.flip.head m
  have f₂ : b ∈ H := by
    by_contra e
    refine i (p.toData.share l p.left z y ?_)
    intro d q
    have w := x q
    rw [f,mem_insert,mem_insert] at w
    rcases w with rfl|rfl|m
    · exact p.tail u
    · exact (e q).elim
    exact p.head m
  have ab : a ≠ b := fun w => disjoint_left.mp p.ab u (w.symm ▸ v)
  have pair : ({a,b} : Finset α) ⊆ U :=
    insert_subset (p.first u) (singleton_subset_iff.mpr (p.flip.first v))
  exact ⟨H,g.three l c (card_pair ab) pair (insert_subset f₁ (singleton_subset_iff.mpr f₂)) y z,x⟩

theorem Flat.extra_paid (p : Flat R G tip U V W E A B h)
    (g : Residue M F U R G) (t : Extra R G tip V T)
    (c : ∀ L ∈ others R V W, defaultBill U L ⊆ C) : Pays C T := by
  obtain ⟨S,j,n⟩ := p.toTops.open_arrow p.left t
  have e : S ∈ others R V W := other.mpr ⟨j,(p.far n).symm,fun q =>
    p.flip.out (q ▸ p.request n (mem_insert_self _ _))⟩
  have s : A ⊆ proposal R G tip V := by rw [proposal,p.va];exact subset_insert _ _
  exact ⟨_,g.three j (c _ e) p.asize p.first s n.2
    (p.toTops.proposal_card p.left p.prime),proposed t⟩

end Sauer.Rigidity
