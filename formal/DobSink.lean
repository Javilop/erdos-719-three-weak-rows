import DobFourth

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

def LoneTip (R G : Family α) (tip : Finset α → α) : Prop :=
  ∀ {V W A B}, Peers R G tip V W → Peers R G tip A B → tip V = tip A

structure Twins (R G : Family α) (tip : Finset α → α) (V W A B : Finset α) : Prop where
  x : Peers R G tip V W
  y : Peers R G tip A B
  neq : tip V ≠ tip A

theorem Twins.left (t : Twins R G tip V W A B) :
    Triad R G V W A := by
  refine ⟨t.x.u,t.x.v,t.y.u,t.x.distinct,fun i => t.neq (congrArg tip i),?_⟩
  exact fun i => t.neq (t.x.eq.trans (congrArg tip i))

theorem Twins.flip (t : Twins R G tip V W A B) : Twins R G tip V W B A :=
  ⟨t.x,t.y.flip,fun e => t.neq (e.trans t.y.eq.symm)⟩

theorem Twins.four (t : Twins R G tip V W A B) :
    Senders R G {V,W,A,B} ∧ ({V,W,A,B} : Family α).card = 4 ∧
      ∀ S ∈ ({V,W,A,B} : Family α), ∃ L, Peers R G tip S L := by
  have f : ∀ S ∈ ({V,W,A,B} : Family α), ∃ L, Peers R G tip S L := by
    intro S j
    simp only [mem_insert,mem_singleton] at j
    rcases j with rfl|rfl|rfl|rfl
    · exact ⟨_,t.x⟩
    · exact ⟨_,t.x.flip⟩
    · exact ⟨_,t.y⟩
    exact ⟨_,t.y.flip⟩
  have g : ∀ S ∈ ({V,W,A,B} : Family α), Node R G S := by
    intro S i;obtain ⟨_,j⟩ := f _ i;exact j.u
  refine ⟨⟨fun _ i => (g _ i).row,fun _ i => (g _ i).dual⟩,?_,f⟩
  rw [card_insert_of_notMem (by simp [t.x.distinct,t.left.ac,t.flip.left.ac]),
    card_insert_of_notMem (by simp [t.left.bc,t.flip.left.bc]),card_pair t.y.distinct]

theorem Scarce.aim_four (m : Scarce R G tip) (t : Twins R G tip V W A B)
    (j : S ∈ R) (n : S ≠ V) (w : S ≠ W) (u : S ≠ A) (v : S ≠ B)
    (f : ∀ X ∈ ({V,W,A,B} : Family α), ∀ Y ∈ R, Arrow R G tip X Y → Y = S) : False :=
  m.stop (m.toTops.one_target t.four.1 j (by simp [n,w,u,v]) t.four.2.1.ge f)

theorem Scarce.no_sinks (m : Scarce R G tip) (t : Twins R G tip V W A B)
    (v : Sink R G tip V) (w : Sink R G tip W)
    (a : Sink R G tip A) (b : Sink R G tip B) : False := by
  obtain ⟨P,j,x,y,_⟩ := m.concentrate t.left v w a
  obtain ⟨Q,k,r,s,_⟩ := m.concentrate t.flip.left v w b
  obtain rfl := m.toTops.single_arrow v.row v.dual k j r.1 x.1
  have f {X} (z : Node R G X) (h : Arrow R G tip X Q) : Q ≠ X :=
    fun e => m.toTops.no_loop z.row (e ▸ h)
  refine m.aim_four t k (f v.toNode x.1) (f w.toNode x.2.1)
    (f a.toNode y.2.1) (f b.toNode s.2.1) ?_
  intro X i Y l h
  have z : Arrow R G tip X Q := by
    simp only [mem_insert,mem_singleton] at i
    rcases i with rfl|rfl|rfl|rfl
    · exact x.1
    · exact x.2.1
    · exact y.2.1
    exact s.2.1
  exact m.toTops.single_arrow (t.four.1.rows i) (t.four.1.dual _ i) l k h z

end Sauer.Rigidity
