import DobPlanSolo

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Rigidity
open Sauer.Exchanges Sauer.Exchanges.Triples
variable {α : Type*} [DecidableEq α]
variable {F M J K C D G L N R X Y Z : Family α}
variable {U V W H S A B T P Q E I O D' Z' A' B' V' W' L' Y' : Finset α}
variable {a b d e f h i j x y z u v t w p q r s c o g a' b' d' y' : α}
variable {l k n : ℕ} {tip : Finset α → α}

structure Couple (R G : Family α) (tip : Finset α → α)
    (V W : Finset α) (d g b c e f : α) : Prop extends Mirror R G V W d g b c e f where
  shelf : Shelves R G {V,W} tip
  stop : ¬Saves R G 3

theorem Couple.flip (p : Couple R G tip V W d g b c e f) :
    Couple R G tip W V d g e f b c :=
  ⟨p.toMirror.flip,by rw [pair_comm];exact p.shelf,p.stop⟩

theorem Couple.bill (p : Couple R G tip V W d g b c e f) :
    Fixed R G {V,W} tip (catalog V W d b c) := ⟨p.shelf.paired p.toMirror,p.stop⟩

theorem Couple.rev (p : Couple R G tip V W d g b c e f) :
    Fixed R G {V,W} tip (catalog W V d e f) := by
  rw [pair_comm V W]
  exact p.flip.bill

theorem Couple.capped (p : Couple R G tip V W d g b c e f)
    (i : A ∈ R \ {V,W}) (k : Dual R G A) (s : proposal R G tip A ⊆ V) :
    proposal R G tip A = V.erase g := by
  have u := p.shelf.toData.size p.left.row
  have t := (p.shelf.rest _ i).proposal_card k
  obtain ⟨x,j,y⟩ : ∃ x ∈ V, x ∉ proposal R G tip A := by
    by_contra! h
    have := card_le_card (show V ⊆ proposal R G tip A from fun _ z => h _ z)
    omega
  have v : proposal R G tip A = V.erase x :=
    eq_of_subset_of_card_le (fun _ z => mem_erase.mpr ⟨fun h => y (h ▸ z),s z⟩)
      (by rw [card_erase_of_mem j,u,t])
  have n := p.bill.expensive i k
  rw [v] at n
  rcases (p.showV _).mp j with rfl|rfl|rfl|rfl
  · exact (n (by simp [catalog])).elim
  · exact v
  · exact (n (by simp [catalog])).elim
  exact (n (by simp [catalog])).elim

theorem Couple.cut (p : Couple R G tip V W d g b c e f)
    (i : A ∈ R \ {V,W}) (k : Dual R G A) :
    proposal R G tip A = V.erase g ∨ proposal R G tip A = W.erase g := by
  obtain ⟨Z,z,m⟩ := p.bill.ricochet i k
  rcases mem_insert.mp z with rfl|h
  · exact .inl (p.capped i k m.2)
  obtain rfl := mem_singleton.mp h
  exact .inr (p.flip.capped (by rwa [pair_comm]) k m.2)

theorem Couple.less (p : Couple R G tip V W d g b c e f)
    (i : A ∈ R \ {V,W}) (j : B ∈ R \ {V,W}) (k : Dual R G A) (l : Dual R G B)
    (h : A ≠ B) :
    (proposal R G tip A = V.erase g ∧ proposal R G tip B = W.erase g) ∨
    (proposal R G tip B = V.erase g ∧ proposal R G tip A = W.erase g) := by
  have z : proposal R G tip A ≠ proposal R G tip B :=
    fun r => h (p.bill.distinguish i j k l r)
  rcases p.cut i k with x|x <;> rcases p.cut j l with y|y
  · exact (z (x.trans y.symm)).elim
  · exact .inl ⟨x,y⟩
  · exact .inr ⟨y,x⟩
  exact (z (x.trans y.symm)).elim

theorem Couple.limited (p : Couple R G tip V W d g b c e f)
    (i : A ∈ R \ {V,W}) (j : B ∈ R \ {V,W}) (k : Dual R G A) (l : Dual R G B)
    (h : A ≠ B) (t : S ∈ R \ {V,W}) (u : Dual R G S) : S = A ∨ S = B := by
  rcases p.less i j k l h with ⟨x,y⟩|⟨y,x⟩ <;> rcases p.cut t u with z|z
  · exact .inl (p.bill.distinguish t i u k (z.trans x.symm))
  · exact .inr (p.bill.distinguish t j u l (z.trans y.symm))
  · exact .inr (p.bill.distinguish t j u l (z.trans y.symm))
  exact .inl (p.bill.distinguish t i u k (z.trans x.symm))

end Sauer.Rigidity
