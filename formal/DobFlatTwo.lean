import DobFlatForce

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

theorem twin (c : A.card = 2) (m : a ∈ A) :
    ∃ b ∈ A, b ≠ a ∧ ∀ x ∈ A, x ≠ b → x = a := by
  obtain ⟨b,h⟩ := card_eq_one.mp (show (A.erase a).card = 1 by rw [card_erase_of_mem m,c])
  have u := mem_erase.mp (show b ∈ A.erase a from h.symm ▸ mem_singleton_self _)
  refine ⟨b,u.2,u.1,?_⟩
  intro x i k
  by_contra v
  exact k (mem_singleton.mp (h ▸ (mem_erase.mpr ⟨v,i⟩ : x ∈ A.erase a)))

theorem Flat.chosen (p : Flat R G tip U V W E A B h)
    (g : Residue M F U R G) (a' : a ∈ A) (q : Private M F U P)
    (t : Owner U P a z) (m : x ∈ E) : z ≠ x := by
  rintro rfl
  have b : B ⊆ P := by
    intro i j
    exact t.mem.mpr (.inr ⟨fun f => disjoint_left.mp p.ab a' (f ▸ j),p.flip.first j⟩)
  have s : (insert z B).card = 3 := by
    rw [card_insert_of_notMem (disjoint_left.mp p.eb m),p.bsize]
  obtain ⟨u,n⟩ := g.mem.mp p.right
  exact n (q.only _ u (touching_face ((g.toData.size u).trans (g.uniform _ q.mem).symm)
    (by rw [s,g.toData.size u] : (insert z B).card + 1 = W.card)
    (insert_subset (p.flip.head m) p.flip.tail) (insert_subset t.fresh b)))

theorem Flat.opposite (p : Flat R G tip U V W E A B h)
    (g : Residue M F U R G) (y : ¬ Saves M F 2) (u : a ∈ A) (r : x ∈ E)
    (dA : d ∈ A) (f : Selected M F U d) :
    ∃ z, z ≠ x ∧ Ask F (others R V W) U a z := by
  by_cases i : a ∈ marks M F U
  · obtain ⟨j,P,q,k⟩ := marked.mp i
    obtain ⟨b,z,t⟩ := g.toData.outside g.row q.mem q.out q.hit
    have e : b = a := q.hit.unique t.hole t.not_hole j k
    subst b
    refine ⟨_,p.chosen g u q t r,P,q.mem,t,⟨?_⟩⟩
    intro L l w
    obtain ⟨s,n⟩ := g.mem.mp (other.mp l).1
    exact n (q.only _ s w)
  obtain ⟨b,j,n,k⟩ := twin p.asize u
  have s : Selected M F U b := by
    refine ⟨p.first j,?_⟩
    intro y q
    by_contra l
    exact i ((k y ((f.2 _ q).symm ▸ dA) l) ▸ q)
  obtain ⟨z,l,w,_⟩ := twin p.es r
  obtain ⟨i,u',o,q⟩ := p.flip.force g y s l
  have e := k i u' o
  subst i
  rw [others_comm] at q
  exact ⟨z,w,q⟩

end Sauer.Rigidity
