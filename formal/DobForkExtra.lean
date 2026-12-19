import DobForkOnly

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

theorem Ordinary.only_arrow (m : Ordinary M F tip U) (k : Extra M F tip U T)
    (j : V ∈ M) (l : Touch V T) (e : V ≠ U) : Arrow M F tip U V := by
  obtain ⟨t,d,n,o⟩ := k
  have nt := m.toData.off_row m.row t o
  obtain ⟨b,x,g⟩ := owner_coords ((m.toData.size j).trans (m.uniform _ t).symm)
    l (fun s => nt (s ▸ j))
  refine ⟨⟨T,t,d,n,o⟩,?_⟩
  have neq : b ≠ tip U := by
    rintro rfl
    exact e (m.maximum.2.1 _ j _ m.row (g.hole_inj (back o)))
  have out : b ∉ marks M F U := by
    intro mb
    obtain ⟨P,p,h⟩ := m.top.get mb
    apply e (p.only _ j ?_)
    refine touching_face ((m.toData.size j).trans (m.uniform _ p.mem).symm)
      (C := T.erase b) ?_ (by rw [g.eq];exact subset_insert _ _) ?_
    · rw [card_erase_of_mem g.hole,m.uniform _ t,m.toData.size j]
    intro a ha
    simp only [mem_erase,o.mem] at ha
    rw [h.mem]
    grind
  have q : proposal M F tip U ⊆ T := proposed ⟨t,d,n,o⟩
  exact fun a f => g.mem.mpr (.inr ⟨fun h =>
    (mem_insert.mp (show b ∈ proposal M F tip U from h ▸ f)).elim neq out,q f⟩)

theorem Forked.extends_row (p : Forked R G tip V W A B d g b c e f) :
    ∃ x ∈ A ∩ B, Extra R G tip A (insert x (V.erase g)) := by
  obtain ⟨_,_,⟨T,k⟩,_⟩ := p.bill.ricochet p.cp.left p.dualA
  obtain ⟨a,n,o⟩ := k.2
  have i : a ∈ Core R G A := mem_sdiff.mpr ⟨o.hole,n⟩
  rw [p.coreA] at i
  obtain ⟨x,j,q,_⟩ := twin p.cp.core i
  have r : x ∈ T := o.mem.mpr (.inr ⟨q,(mem_inter.mp j).1⟩)
  have z : V.erase g ⊆ T := p.orderA ▸ proposed k
  have t : x ∉ V.erase g := fun l => disjoint_left.mp p.shy j (mem_erase.mp l).2
  have w : insert x (V.erase g) = T := eq_of_subset_of_card_le (insert_subset r z)
    (by rw [p.shelf.uniform _ k.1,card_insert_of_notMem t,
      p.shelf.toData.short p.left.row ((p.showV _).mpr (.inr (.inl rfl)))])
  exact ⟨x,j,w.symm ▸ k⟩

theorem Forked.extra_only (p : Forked R G tip V W A B d g b c e f) (k : Extra R G tip A T)
    (i : U ∈ R) (n : U ≠ A) (q : Touch U T) : U = V := by
  have b := p.shelf.rest _ p.cp.left
  exact p.shelf.toData.share i p.left.row (b.proposal_card p.dualA) (b.only_arrow k i q n).2
    (by rw [p.orderA];exact erase_subset _ _)

theorem Forked.spare (p : Forked R G tip V W A B d g b c e f) :
    Private R G B (insert d (insert f (A ∩ B))) := by
  have j := p.shelf.rest _ p.cp.right
  obtain ⟨P,k,w⟩ := j.top.get (show e ∈ marks R G B by rw [p.flip.marksA];simp)
  have a : B.erase e = insert f (A ∩ B) := by
    ext x
    rw [mem_erase,p.showB x,mem_insert]
    have n : x ∈ A ∩ B → x ≠ e :=
      fun h v => disjoint_left.mp p.off h (v.symm ▸ (p.showW _).mpr (.inr (.inr (.inl rfl))))
    have := p.left.diff
    grind
  rwa [w.eq,p.focusB,a] at k

end Sauer.Rigidity
