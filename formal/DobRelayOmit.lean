import DobRelayPay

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

theorem Slice.without_extra (l : Slice U E A a d b) (p : Rect R G tip V W E A B h)
    (g : Residue M F U R G) (r : ¬∃ T, Extra R G tip V T) : Saves M F 2 := by
  obtain ⟨D,c⟩ := p.toTops.defaults U (erase_subset V R)
  obtain ⟨C,j,n,k,s,u⟩ := l.pay p c.unif c.bound c.inside (fun _ q => (r ⟨_,q⟩).elim)
  obtain ⟨i,f⟩ := g.selected
  refine g.covered f j n k ?_
  intro L v
  by_cases q : L = V
  · subst L;exact s
  exact (c.demands _ (mem_erase.mpr ⟨q,v⟩)).trans u

theorem Slice.send (l : Slice U E A a d b) (p : Rect R G tip V W E A B h)
    (i : L' ∈ R) (n : Arrow R G tip V L') (f : α → Prop)
    (short : (wants U L' f).card ≤ 1) :
    ∃ C, Uniform 3 C ∧ C.card ≤ 3 * R.card ∧ Covers G C ∧
      wants U L' f ⊆ C ∧ ∀ S ∈ R, S ≠ L' → defaultBill U S ⊆ C := by
  have v := wants_two (U := U) (p.toData.size i) f
  have j : L' ∈ R.erase V := mem_erase.mpr ⟨by
    rintro rfl;exact p.toTops.no_loop p.left n,i⟩
  have r : Prescribed L' (insert (proposal R G tip V) (wants U L' f)) := by
    refine ⟨?_,?_,(card_insert_le _ _).trans (by omega)⟩
    · intro Z z
      rcases mem_insert.mp z with rfl|u
      · exact p.toTops.proposal_card p.left p.prime
      exact v.1 _ u
    intro Z z
    rcases mem_insert.mp z with rfl|u
    · exact n.2
    exact v.2.1 _ u
  obtain ⟨D,c,k,t,z,y⟩ := p.toTops.one_ticket (erase_subset _ _) j r U
  have q : ∀ T, Extra R G tip V T → Pays D T :=
    fun _ e => ⟨_,z (mem_insert_self _ _),proposed e⟩
  obtain ⟨C,o,w,m,s,u⟩ := l.pay p c k t q
  refine ⟨_,o,w,m,((subset_insert _ _).trans z).trans u,?_⟩
  intro S j' r'
  by_cases e : S = V
  · subst S;exact s
  exact (y _ (mem_erase.mpr ⟨e,j'⟩) r').trans u

theorem Slice.target (l : Slice U E A a d b) (p : Rect R G tip V W E A B h)
    (g : Residue M F U R G) (y : ¬Saves M F 2) :
    ∃ V' ∈ R, Arrow R G tip V V' ∧ (U ∩ V').card = 2 := by
  obtain ⟨T,t⟩ := Classical.byContradiction fun n => y (l.without_extra p g n)
  obtain ⟨L,i,k⟩ := p.toTops.open_arrow p.left t
  refine ⟨L,i,k,?_⟩
  by_contra f
  have u : wants U L (fun _ => True) = ∅ := by
    ext z;rw [want];simp [f]
  obtain ⟨C,c,q,j,s,r⟩ := l.send p i k (fun _ => True) (by rw [u,card_empty];decide)
  obtain ⟨d,a⟩ := g.selected
  refine y (g.covered a c q j ?_)
  intro S m
  by_cases e : S = L
  · subst S;exact s
  exact r _ m e

end Sauer.Rigidity
