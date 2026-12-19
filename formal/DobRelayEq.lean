import DobRelayOmit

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

theorem Slice.inbound (l : Slice U E A a d b) (p : Rect R G tip V W E A B h)
    (g : Residue M F U R G) (s : Selected M F U i)
    (j : V' ∈ R) (n : Arrow R G tip V V') (t : (U ∩ V').card = 2)
    (f : x ∈ V' \ U) (r : S ∈ R) (e : S ≠ V')
    (x' : Swap U V' S i x) : Saves M F 2 := by
  obtain ⟨C,c,k,m,q,u⟩ :=
    l.send p j n (· ≠ x) (wants_short (p.toData.size j) t f)
  exact g.redirect s r e x'.1 x'.2.1 x'.2.2 c k m q u

theorem Rect.request (p : Rect R G tip V W E A B h)
    (n : Arrow R G tip V V') : insert h A ⊆ V' := by
  have k := n.2
  rw [proposal,p.va,p.vh] at k
  exact k

theorem Rect.out (p : Rect R G tip V W E A B h) : h ∉ V :=
  p.vh ▸ (p.top _ p.left).out

theorem Rect.far (p : Rect R G tip V W E A B h) (n : Arrow R G tip V V') : V ≠ V' :=
  fun e => p.out (e.symm ▸ p.request n (mem_insert_self _ _))

theorem Rect.clean (p : Rect R G tip V W E A B h)
    (j : V' ∈ R) (n : Arrow R G tip V V') : Disjoint E V' := by
  apply disjoint_left.mpr
  intro i q u
  have k : (insert i A).card = 3 := by
    rw [card_insert_of_notMem (disjoint_left.mp p.ea q),p.asize]
  exact p.far n (p.toData.share p.left j k (insert_subset (p.head q) p.tail)
    (insert_subset u ((subset_insert _ _).trans (p.request n))))

theorem Slice.pair_eq (l : Slice U E A a d b) (p : Rect R G tip V W E A B h)
    (g : Residue M F U R G) (s : Selected M F U i) (y : ¬Saves M F 2)
    (j : V' ∈ R) (n : Arrow R G tip V V') (t : (U ∩ V').card = 2) :
    i ∈ U ∩ V ↔ i ∈ U ∩ V' := by
  have x : b ∈ V \ U := mem_sdiff.mpr ⟨p.tail l.last,l.new⟩
  have z : b ∈ V' \ U :=
    mem_sdiff.mpr ⟨p.request n (mem_insert_of_mem l.last),l.new⟩
  have r : d ∈ U ∩ V := mem_inter.mpr ⟨(mem_inter.mp l.second).1,p.tail (mem_inter.mp l.second).2⟩
  have k : d ∈ U ∩ V' :=
    mem_inter.mpr ⟨(mem_inter.mp l.second).1,p.request n (mem_insert_of_mem (mem_inter.mp l.second).2)⟩
  constructor
  · intro f
    by_contra e
    exact y (l.inbound p g s j n t z p.left (p.far n)
      (swap_of_inter (l.split p) f e x k r))
  intro f
  by_contra e
  exact y (l.outbound p g s j (p.far n).symm (swap_of_inter t f e z r k))

end Sauer.Rigidity
