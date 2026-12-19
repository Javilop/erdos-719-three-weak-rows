import DobCoupled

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

theorem Forked.coreA (p : Forked R G tip V W A B d g b c e f) :
    Core R G A = A ∩ B := by
  have v := p.cp.first
  rw [peel_marks p.shelf.rows p.cp.left] at v
  refine eq_of_subset_of_card_le ?_ ?_
  · intro i j
    obtain ⟨k,n⟩ := mem_sdiff.mp j
    exact (mem_union.mp (show i ∈ A ∩ B ∪ marks R G A from by
      exact (congrArg (fun S => i ∈ S) v).mp k)).resolve_right n
  rw [p.cp.core,(show Node R G A from ⟨(mem_sdiff.mp p.cp.left).1,p.dualA⟩).core p.shelf.toData]

theorem Forked.coreB (p : Forked R G tip V W A B d g b c e f) :
    Core R G B = A ∩ B := p.flip.coreA.trans (inter_comm B A)

theorem Forked.focusB (p : Forked R G tip V W A B d g b c e f) : tip B = d :=
  p.cp.eq.symm.trans p.focus

theorem Forked.stemA (p : Forked R G tip V W A B d g b c e f) :
    stem R G tip A = insert d (A ∩ B) := by
  rw [stem,p.focus,← p.coreA]
  rfl

theorem Forked.stemB (p : Forked R G tip V W A B d g b c e f) :
    stem R G tip B = insert d (A ∩ B) := p.flip.stemA.trans (by rw [inter_comm])

theorem Forked.shy (p : Forked R G tip V W A B d g b c e f) :
    Disjoint (A ∩ B) V := by
  have i : A ∈ R := (mem_sdiff.mp p.cp.left).1
  have n : A ≠ V := fun t => (mem_sdiff.mp p.cp.left).2 (mem_insert.mpr (.inl t))
  have s : marks R G A ⊆ V := ((subset_insert _ _).trans
    (show proposal R G tip A ⊆ V by rw [p.orderA];exact erase_subset _ _))
  have e : marks R G A = A ∩ V :=
    eq_of_subset_of_card_le (subset_inter mark_sub s)
      ((p.shelf.toData.meet i p.left.row n).trans (Eq.symm p.dualA).le)
  rw [← p.coreA]
  exact disjoint_left.mpr fun _ j t =>
    (mem_sdiff.mp j).2 (e.symm ▸ mem_inter.mpr ⟨(mem_sdiff.mp j).1,t⟩)

theorem Forked.off (p : Forked R G tip V W A B d g b c e f) :
    Disjoint (A ∩ B) W := by rw [inter_comm];exact p.flip.shy

theorem Forked.showA (p : Forked R G tip V W A B d g b c e f) (x : α) :
    x ∈ A ↔ x ∈ A ∩ B ∨ x = b ∨ x = c := by
  have v := p.cp.first
  rw [peel_marks p.shelf.rows p.cp.left,p.marksA] at v
  have z := congrArg (fun S => x ∈ S) v
  simpa only [mem_union,mem_insert,mem_singleton] using iff_of_eq z

theorem Forked.showB (p : Forked R G tip V W A B d g b c e f) (x : α) :
    x ∈ B ↔ x ∈ A ∩ B ∨ x = e ∨ x = f := by
  rw [inter_comm];exact p.flip.showA x

end Sauer.Rigidity
