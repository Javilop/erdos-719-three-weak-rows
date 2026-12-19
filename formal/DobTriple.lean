import DobGraph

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

structure Triad (R G : Family α) (A B S : Finset α) : Prop where
  a : Node R G A
  b : Node R G B
  c : Node R G S
  ab : A ≠ B
  ac : A ≠ S
  bc : B ≠ S

def Costly (R G : Family α) (tip : Finset α → α) (A B P : Finset α) : Prop :=
  Arrow R G tip A P ∧ Arrow R G tip B P ∧ proposal R G tip A ≠ proposal R G tip B

def ConflictFree (R G : Family α) (tip : Finset α → α) (A B : Finset α) : Prop :=
  ∀ {P Q}, Link R G tip A P → Link R G tip B Q → Peers R G tip P Q → False

def UnderControl (R G : Family α) (tip : Finset α → α) (A B S : Finset α) : Prop :=
  ∀ P ∈ R, Costly R G tip A B P → Costly R G tip B S P → Costly R G tip A S P → False

theorem Triad.all (v : Triad R G A B S) : Senders R G {A,B,S} := by
  refine ⟨insert_subset v.a.row (insert_subset v.b.row (singleton_subset_iff.mpr v.c.row)),?_⟩
  intro P i
  simp only [mem_insert,mem_singleton] at i
  rcases i with rfl|rfl|rfl
  · exact v.a.dual
  · exact v.b.dual
  exact v.c.dual

theorem Triad.count (v : Triad R G A B S) : ({A,B,S} : Family α).card = 3 := by
  rw [card_insert_of_notMem (by simp [v.ab,v.ac]),card_pair v.bc]

theorem ConflictFree.swap (p : ConflictFree R G tip A B) : ConflictFree R G tip B A :=
  fun {_ _} i j k => p j i k.flip

theorem Costly.swap (p : Costly R G tip A B P) : Costly R G tip B A P :=
  ⟨p.2.1,p.1,p.2.2.symm⟩

theorem coord_small (t : ¬Costly R G tip A B P) :
    ∃ Z, ∀ U ∈ ({A,B} : Family α), Arrow R G tip U P → proposal R G tip U = Z := by
  by_cases k : Arrow R G tip A P
  · refine ⟨proposal R G tip A,?_⟩
    intro U i j
    rcases mem_insert.mp i with rfl|i
    · rfl
    obtain rfl := mem_singleton.mp i
    exact Classical.byContradiction fun e => t ⟨k,j,fun a => e a.symm⟩
  refine ⟨proposal R G tip B,?_⟩
  intro U i j
  rcases mem_insert.mp i with rfl|i
  · exact (k j).elim
  rw [mem_singleton.mp i]

theorem two_income (g : ¬Costly R G tip A B P)
    (e : D = {A,B,S}) : (requests R G tip D P).card ≤ 2 := by
  obtain ⟨Z,h⟩ := coord_small g
  have f : requests R G tip D P ⊆ {Z,proposal R G tip S} := by
    intro X i
    obtain ⟨V,l,k,rfl⟩ := requested.mp i
    rw [e] at l
    simp only [mem_insert,mem_singleton] at l
    rcases l with rfl|rfl|rfl
    · exact mem_insert.mpr (.inl (h _ (mem_insert_self _ _) k))
    · exact mem_insert.mpr (.inl (h _ (mem_insert_of_mem (mem_singleton_self _)) k))
    simp
  exact (card_le_card f).trans card_le_two

theorem one_income (m : Tops R G tip) (j : S ∈ R) (g : ¬Costly R G tip A B S)
    (e : D = {A,B,S}) : (requests R G tip D S).card ≤ 1 := by
  obtain ⟨Z,h⟩ := coord_small g
  have f : requests R G tip D S ⊆ {Z} := by
    intro X i
    obtain ⟨V,l,k,rfl⟩ := requested.mp i
    rw [e] at l
    apply mem_singleton.mpr
    refine h _ ?_ k
    simp only [mem_insert,mem_singleton] at l ⊢
    exact l.imp_right fun y => y.resolve_right (fun v => m.no_loop j (v ▸ k))
  exact (card_le_card f).trans (card_singleton _).le

end Sauer.Rigidity
