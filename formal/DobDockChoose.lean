import DobDockMark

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

structure PairedChoice (M F : Family α) (U V : Finset α) (g j : α) (T : Finset α) (x y : α) : Prop where
  mem : T ∈ F
  first : Owner U T j x
  second : Owner V T g y
  new : x ∈ V.erase g
  clear : Isolated (others M U V) T

theorem Shortfall.choose (p : Shortfall M F U R G tip V W d g b c e f)
    (j : a ∈ W) (u : a ∈ U) (n : a ∉ marks M F U) :
    ∃ T x y, PairedChoice M F U V g a T x y := by
  obtain ⟨T,t,x,k⟩ := p.late u n
  have v (L) (s : L ∈ R) (y : Touch L T) : L = V := by
    have := k.books _ s y
    rw [mem_insert,mem_singleton] at this
    exact this.resolve_right fun h => (p.rem.joint s t y k.owner).away (h.symm ▸ j)
  obtain ⟨L,h,z⟩ := k.hit
  have e := v L h z
  subst L
  have l := p.rem.toData.off_row p.rem.row t k.owner
  obtain ⟨b,y,o⟩ := p.rem.toData.outside (p.rem.mem.mp h).1 t l z
  obtain rfl := p.toMirror.omit o k.unpaid
  refine ⟨T,x,y,t,k.owner,o,mem_erase.mpr ⟨fun h => o.not_hole (h ▸ k.owner.fresh),
    (mem_sdiff.mp (p.rem.joint h t z k.owner).new).1⟩,⟨?_⟩⟩
  intro L l q
  obtain ⟨s,r,w⟩ := Rigidity.other.mp l
  exact w (v L (p.rem.mem.mpr ⟨s,r⟩) q)

theorem Residue.raise_leaf (p : Residue M F U R G) (j : V ∈ R) (r : Private R G V S) :
    Private M F V S := by
  apply (peel_private (singleton_subset_iff.mpr p.row) (p.rows ▸ j)).mp
  rwa [←p.rows,←p.family]

theorem Data.clash (m : Data M F) (p : Private M F U P)
    (s : Private M F V S) (t : T ∈ F) (k : Isolated (others M U V) T)
    (tr : ¬Touch P T) (ts : ¬Touch S T) (rs : ¬Touch P S) : False := by
  have a : others M U V ⊆ M := sdiff_subset
  have b : M.card ≤ (others M U V).card + 2 := by
    have n : (M ∩ {U,V}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
    rw [others]
    have := card_sdiff_add_card_inter M {U,V}
    omega
  have e : Packed (others M U V) := fun X i Y b => m.maximum.2.1 X (a i) Y (a b)
  have f : Isolated (others M U V) P :=
    ⟨fun X i h => (Rigidity.other.mp i).2.1 (p.only _ (a i) h)⟩
  have z : Isolated (others M U V) S :=
    ⟨fun X i h => (Rigidity.other.mp i).2.2 (s.only _ (a i) h)⟩
  have d := z.more rs
  have q := (k.more tr).more ts
  have pk := ((e.add f.free).add d.free).add q.free
  have ne := m.maximum.2.2 _ (insert_subset t
    (insert_subset s.mem (insert_subset p.mem (a.trans m.maximum.1)))) pk
  rw [q.card,d.card,f.card] at ne
  omega

end Sauer.Rigidity
