import DobOrder

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Rigidity
open Sauer.Exchanges Sauer.Exchanges.Triples
variable {α : Type*} [DecidableEq α]
variable {F M J K C D G L N R X Y Z : Family α}
variable {U V W H S A B T P Q E I O D' Z' A' B' V' W' L' Y' : Finset α}
variable {a b d e f h i j x y z t w p q r s c o a' b' d' y' : α}
variable {l k n : ℕ} {tip : Finset α → α}

structure Node (R G : Family α) (S : Finset α) : Prop where
  row : S ∈ R
  dual : Dual R G S

structure Link (R G : Family α) (tip : Finset α → α) (V W : Finset α) : Prop where
  source : Node R G V
  target : Node R G W
  arrow : Arrow R G tip V W

def Core (R G : Family α) (V : Finset α) := V \ marks R G V

theorem Peers.u (x : Peers R G tip V W) : Node R G V := ⟨x.left,x.small⟩
theorem Peers.v (x : Peers R G tip V W) : Node R G W := ⟨x.right,x.other⟩

theorem Node.close (s : Node R G V) (t : Node R G W) (p : tip V = tip W) (n : V ≠ W) :
    Peers R G tip V W := ⟨s.row,t.row,n,s.dual,t.dual,p⟩

theorem Link.far (p : Link R G tip V W) (m : Tops R G tip) : tip V ≠ tip W :=
  m.different p.target.row p.arrow

theorem Link.diff (p : Link R G tip V W) (m : Tops R G tip) : V ≠ W :=
  fun i => p.far m (congrArg tip i)

theorem Link.dest (p : Link R G tip V W) (m : Tops R G tip) (i : U ∈ R)
    (q : Arrow R G tip V U) : U = W :=
  m.single_arrow p.source.row p.source.dual i p.target.row q p.arrow

theorem Node.core (p : Node R G V) (m : Data R G) : (Core R G V).card = 2 := by
  rw [Core,card_sdiff_of_subset mark_sub,m.size p.row,show (marks R G V).card = 2 from p.dual]

theorem Node.collision (p : Node R G V) (m : Tops R G tip)
    (j : W ∈ R) (n : V ≠ W) (k : tip V ∈ W) (v : (V ∩ W).card = 2) :
    marks R G V = V ∩ W := by
  refine eq_of_subset_of_card_le ?_ (by rw [v];exact le_of_eq (Eq.symm p.dual))
  intro i h
  refine mem_inter.mpr ⟨mark_sub h,?_⟩
  by_contra x
  obtain ⟨P,r,u⟩ := (m.top _ p.row).get h
  have g : (insert (tip V) (V ∩ W)).card = 3 := by
    rw [card_insert_of_notMem (fun t => (m.top _ p.row).out (mem_inter.mp t).1),v]
  refine n (r.only _ j (touching_face ((m.toData.size j).trans (m.uniform _ r.mem).symm)
    (C := insert (tip V) (V ∩ W)) (by rw [g,m.toData.size j]) (insert_subset k inter_subset_right)
    (insert_subset u.fresh ?_))).symm
  intro b y
  obtain ⟨w,z⟩ := mem_inter.mp y
  exact u.mem.mpr (.inr ⟨fun f => x (f ▸ z),w⟩)

theorem Link.mark_sub (p : Link R G tip V W) : marks R G V ⊆ W :=
  (subset_insert _ _).trans p.arrow.2

theorem Link.pair (p : Link R G tip V W) (m : Tops R G tip) :
    marks R G V = V ∩ W :=
  eq_of_subset_of_card_le (subset_inter Sauer.mark_sub p.mark_sub)
    ((m.toData.meet p.source.row p.target.row (p.diff m)).trans (Eq.symm p.source.dual).le)

theorem Link.inter (p : Link R G tip V W) (m : Tops R G tip) :
    (V ∩ W).card = 2 := by rw [← p.pair m];exact p.source.dual

theorem Link.reverse (p : Link R G tip V W) (m : Tops R G tip)
    (h : tip W ∈ V) (r : ∃ T, Extra R G tip W T) : Link R G tip W V := by
  have y := p.target.collision m p.source.row (p.diff m).symm h
    (by rw [inter_comm];exact p.inter m)
  exact ⟨p.target,p.source,r,insert_subset h (y.symm ▸ inter_subset_right)⟩

end Sauer.Rigidity
