import DobFlatTwo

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

theorem Isolated.more (s : Isolated D T) (n : ¬Touch P T) :
    Isolated (insert P D) T := by
  constructor
  intro X i
  rcases mem_insert.mp i with rfl|j
  · exact n
  exact s.free _ j

theorem Isolated.card (s : Isolated D T) : (insert T D).card = D.card + 1 :=
  card_insert_of_notMem (fun i => s.free _ i (self_touch _))

theorem Residue.replace_three (g : Residue M F U R G)
    (p : Rect R G tip V W E A B h)
    (j : T ∈ F) (k : P ∈ F) (l : Q ∈ F) (n : O ∈ F)
    (t : Isolated (others R V W) T) (r : Isolated (others R V W) P)
    (s : Isolated (others R V W) Q) (w : Isolated (others R V W) O)
    (tr : ¬Touch T P) (ts : ¬Touch T Q) (tw : ¬Touch T O)
    (rs : ¬Touch P Q) (rw : ¬Touch P O) (sw : ¬Touch Q O) : False := by
  have a : others R V W ⊆ M := fun _ i => (g.mem.mp (other.mp i).1).1
  have e : Packed (others R V W) :=
    fun X i Y b => g.maximum.2.1 X (a i) Y (a b)
  have f := r.more tr
  have z := (s.more ts).more rs
  have q := ((w.more tw).more rw).more sw
  have pk := (((e.add t.free).add f.free).add z.free).add q.free
  have ne := g.maximum.2.2 _ (insert_subset n
    (insert_subset l (insert_subset k (insert_subset j (a.trans g.maximum.1))))) pk
  rw [q.card,z.card,f.card,t.card,g.size,p.count] at ne
  omega

theorem apart_small (k : T.card = 4) (q : S.card ≤ 2) (c : T ∩ P ⊆ S) :
    ¬Touch T P := by
  intro t
  have := t.1
  have := card_sdiff_add_card_inter T P
  have := card_le_card c
  omega

end Sauer.Rigidity
