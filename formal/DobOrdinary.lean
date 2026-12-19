import DobOrderly
import RiColour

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

/-- Local versions of the top lemmas. The other rows may carry books. -/
structure Ordinary (R G : Family α) (tip : Finset α → α) (V : Finset α) :
    Prop extends Data R G where
  row : V ∈ R
  many : 2 ≤ (marks R G V).card
  top : Top R G V (tip V)

structure Spine (R G : Family α) (V : Finset α) (d e f : α) : Prop where
  row : V ∈ R
  left : Leaf R G V d e
  right : Leaf R G V d f
  diff : e ≠ f

theorem Spine.flip (p : Spine R G V d e f) : Spine R G V d f e :=
  ⟨p.row,p.right,p.left,p.diff.symm⟩

theorem Spine.sparse (p : Spine R G V d e f) (m : Data R G) :
    (marks R G V).card ≤ 1 := Leaf.low m.maximum m.uniform p.row p.left p.right p.diff

theorem peel_marks (a : D ⊆ R) (i : U ∈ R \ D) :
    marks (R \ D) (Rigidity.peel G D) U = marks R G U := by
  ext x
  simp only [marked,peel_private a i]

theorem Ordinary.support (m : Ordinary M F tip U) (l : Private M F U P) :
    P ⊆ insert (tip U) U := by
  obtain ⟨d,y,o⟩ := m.toData.outside m.row l.mem l.out l.hit
  have h := m.many
  obtain ⟨a,j,k⟩ : ∃ a ∈ marks M F U, a ≠ d := by
    by_contra! h
    have := (card_le_card (show marks M F U ⊆ {d} from fun _ i =>
      mem_singleton.mpr (h _ i))).trans (card_singleton _).le
    omega
  obtain ⟨Q,t,g⟩ := m.top.get j
  have s : y = tip U := by
    by_contra n
    exact apart o g k.symm n (l.meet m.maximum m.row t)
  rw [o.eq,s]
  exact insert_subset (mem_insert_self _ _) ((erase_subset _ _).trans (subset_insert _ _))

theorem Ordinary.bending (m : Ordinary M F tip U) (z : T ∈ F)
    (u : Owner T U a x) (l : Private M F U P) (f : ¬Touch P T) :
    ∃ d, Bent T P a x (tip U) d := by
  obtain ⟨y,d,h⟩ := alternative u l.hit f ((m.toData.size m.row).trans (m.uniform _ z).symm)
    ((m.uniform _ l.mem).trans (m.toData.size m.row).symm)
  have e : y = tip U := (mem_insert.mp (m.support l h.second)).resolve_right
    (fun j => (u.mem.mp j).elim h.yx (fun k => h.hy k.2))
  exact ⟨d,e ▸ h⟩

theorem Ordinary.low (m : Ordinary M F tip U) (o : Owner U T d y) (n : y ≠ tip U)
    (g : ¬Two M F T U) : Dual M F U ∧ d ∈ marks M F U := by
  have no : ((marks M F U).erase d).card < 2 :=
    Nat.lt_of_not_ge fun k => g (m.top.available o n.symm k)
  have s := m.many
  by_cases f : d ∈ marks M F U
  · rw [card_erase_of_mem f] at no
    exact ⟨show (marks M F U).card = 2 by omega,f⟩
  rw [erase_eq_of_notMem f] at no
  omega

theorem Ordinary.one_option (m : Ordinary M F tip U)
    (o : Owner U T d y) (n : y ≠ tip U) : Single M F T U := by
  have s := m.many
  obtain ⟨a,j,k⟩ : ∃ a ∈ marks M F U, a ≠ d := by
    by_contra! h
    have := (card_le_card (show marks M F U ⊆ {d} from fun _ i =>
      mem_singleton.mpr (h _ i))).trans (card_singleton _).le
    omega
  obtain ⟨P,t,g⟩ := m.top.get j
  exact ⟨P,t,apart g o k n.symm⟩

theorem Ordinary.blind (m : Ordinary M F tip U)
    (o : Owner U T d y) (n : y ≠ tip U)
    (g : ¬Two M F T U) (t : T ∈ F) (r : T ∉ M)
    (j : V ∈ contacts M T) : tip U ∉ V := by
  have e := (m.low o n g).2
  obtain ⟨P,p,h⟩ := m.top.get e
  have x : tip U ∉ T := fun a => (o.mem.mp a).elim n.symm (fun b => m.top.out b.2)
  have yb : Owner T P y (tip U) := by
    refine ⟨o.fresh,x,?_⟩
    rw [o.eq,h.eq,erase_insert (show y ∉ U.erase d from fun k => o.new (mem_erase.mp k).2)]
  obtain ⟨v,a⟩ := in_contact.mp j
  obtain ⟨b,w,u⟩ := m.toData.outside v t r a
  intro f
  have z : tip U = b := ((back u).mem.mp f).resolve_right (fun k => x k.2)
  subst b
  exact m.top.out (p.only V v ((back u).new_inj yb) ▸ f)

end Sauer.Rigidity
