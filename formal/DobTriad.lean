import DobTriple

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

theorem receiver_sep (m : Tops R G tip) (s : Senders R G D)
    (p : ∀ X ∈ D, ∀ Y ∈ D, X ≠ Y → ConflictFree R G tip X Y)
    (i : U ∈ R) (j : V ∈ R) (a : Dual R G U) (b : Dual R G V)
    (r : (requests R G tip D U).Nonempty) (l : (requests R G tip D V).Nonempty)
    (k : tip U = tip V) : U = V := by
  obtain ⟨_,u⟩ := r
  obtain ⟨_,v⟩ := l
  obtain ⟨X,x,f,_⟩ := requested.mp u
  obtain ⟨Y,y,g,_⟩ := requested.mp v
  by_cases n : X = Y
  · subst X;exact m.single_arrow (s.rows y) (s.dual _ y) i j f g
  exact Classical.byContradiction fun d => p X x Y y n ⟨⟨s.rows x,s.dual _ x⟩,⟨i,a⟩,f⟩
    ⟨⟨s.rows y,s.dual _ y⟩,⟨j,b⟩,g⟩ ⟨i,j,d,a,b,k⟩

theorem Triad.budget (t : Triad R G A B S) (m : Tops R G tip)
    (k : UnderControl R G tip A B S)
    (u : ¬Costly R G tip A B S) (v : ¬Costly R G tip A S B) (w : ¬Costly R G tip B S A)
    (r : ConflictFree R G tip A B) (l : ConflictFree R G tip A S)
    (n : ConflictFree R G tip B S) : Transfer R G tip {A,B,S} := by
  have e : ({A,B,S} : Family α) = {B,S,A} := by ext i;simp only [mem_insert,mem_singleton];grind
  have f : ({A,B,S} : Family α) = {A,S,B} := by rw [pair_comm B S]
  refine ⟨t.all,?_,?_,?_⟩
  · intro P i
    by_cases q : Costly R G tip A B P
    · by_cases s : Costly R G tip B S P
      · exact two_income (k P i q s) f
      exact two_income s e
    exact two_income q rfl
  · intro P i
    simp only [mem_insert,mem_singleton] at i
    rcases i with rfl|rfl|rfl
    · exact one_income m t.a.row w e
    · exact one_income m t.b.row v f
    exact one_income m t.c.row u rfl
  intro U i V j
  refine receiver_sep m t.all ?_ i j
  intro X x Y y d
  simp only [mem_insert,mem_singleton] at x y
  rcases x with rfl|rfl|rfl <;> rcases y with rfl|rfl|rfl
  · exact (d rfl).elim
  · exact r
  · exact l
  · exact r.swap
  · exact (d rfl).elim
  · exact n
  · exact l.swap
  · exact n.swap
  exact (d rfl).elim

theorem Triad.three (t : Triad R G A B S) (m : Tops R G tip)
    (k : UnderControl R G tip A B S)
    (u : ¬Costly R G tip A B S) (v : ¬Costly R G tip A S B) (w : ¬Costly R G tip B S A)
    (r : ConflictFree R G tip A B) (l : ConflictFree R G tip A S)
    (n : ConflictFree R G tip B S) : Saves R G 3 := by
  have h := m.save_transfers (t.budget m k u v w r l n)
  rw [t.count] at h
  exact h

end Sauer.Rigidity
