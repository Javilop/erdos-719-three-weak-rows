import DobRelayDone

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

structure Flat (R G : Family α) (tip : Finset α → α)
    (U V W E A B : Finset α) (h : α) : Prop extends Rect R G tip V W E A B h where
  ux : U = A ∪ B

theorem Rect.flat (p : Rect R G tip V W E A B h) (g : Residue M F U R G)
    (q : (U ∩ V).card = 2) (t : (U ∩ W).card = 2) (e : U ∩ E = ∅) :
    Flat R G tip U V W E A B h := by
  have va : U ∩ V = U ∩ A := by rw [p.vx,inter_union_distrib_left,e,empty_union]
  have wb : U ∩ W = U ∩ B := by rw [p.wx,inter_union_distrib_left,e,empty_union]
  have r : U ∩ A = A := eq_of_subset_of_card_le inter_subset_right (by rw [← va,p.asize,q])
  have s : U ∩ B = B := eq_of_subset_of_card_le inter_subset_right (by rw [← wb,p.bsize,t])
  have sub : A ∪ B ⊆ U := union_subset (r ▸ inter_subset_left) (s ▸ inter_subset_left)
  exact ⟨p,(eq_of_subset_of_card_le sub (by rw [g.toData.size g.row,
    card_union_of_disjoint p.ab,p.asize,p.bsize])).symm⟩

theorem Flat.flip (p : Flat R G tip U V W E A B h) : Flat R G tip U W V E B A h :=
  ⟨p.toRect.flip,p.ux.trans (union_comm _ _)⟩

theorem Flat.first (p : Flat R G tip U V W E A B h) : A ⊆ U := by
  rw [p.ux];exact subset_union_left

theorem Flat.cold (p : Flat R G tip U V W E A B h) : Disjoint U E := by
  rw [p.ux,disjoint_union_left]
  exact ⟨p.ea.symm,p.eb.symm⟩

theorem Flat.outside (p : Flat R G tip U V W E A B h) : h ∉ U := by
  intro i
  rw [p.ux] at i
  exact (mem_union.mp i).elim (fun k => p.out (p.tail k)) (fun k => p.flip.out (p.flip.tail k))

theorem Flat.face (p : Flat R G tip U V W E A B h) : U ∩ V = A := by
  apply Subset.antisymm _ (subset_inter p.first p.tail)
  intro x i
  obtain ⟨k,s⟩ := mem_inter.mp i
  rw [p.vx,mem_union] at s
  exact s.resolve_left (disjoint_left.mp p.cold k)

theorem Flat.diff (p : Flat R G tip U V W E A B h) : V \ U = E := by
  ext i
  constructor
  · intro j
    obtain ⟨k,s⟩ := mem_sdiff.mp j
    rw [p.vx,mem_union] at k
    exact k.resolve_right (fun v => s (p.first v))
  exact fun q => mem_sdiff.mpr ⟨p.head q,disjoint_left.mp p.cold.symm q⟩

def others (R : Family α) (V W : Finset α) := R \ {V,W}

theorem other : T ∈ others R V W ↔ T ∈ R ∧ T ≠ V ∧ T ≠ W := by
  simp [others]

theorem others_comm : others R V W = others R W V := by rw [others,others,pair_comm]

theorem Rect.count (p : Rect R G tip V W E A B h) :
    R.card = (others R V W).card + 2 := by
  have s : ({V,W} : Family α) ⊆ R := insert_subset p.left (singleton_subset_iff.mpr p.right)
  have f := card_le_card s
  rw [others,card_sdiff_of_subset s,card_pair p.distinct]
  rw [card_pair p.distinct] at f
  omega

end Sauer.Rigidity
