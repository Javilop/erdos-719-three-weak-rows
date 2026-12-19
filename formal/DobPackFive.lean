import DobPack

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

theorem Data.five (m : Data M F) (a : R ⊆ M) (b : M.card ≤ R.card + 4)
    (j : T ∈ F) (k : P ∈ F) (l : Q ∈ F) (n : O ∈ F) (i : I ∈ F)
    (t : Isolated R T) (r : Isolated R P) (s : Isolated R Q) (w : Isolated R O) (u : Isolated R I)
    (tr : ¬Touch T P) (ts : ¬Touch T Q) (tw : ¬Touch T O) (tu : ¬Touch T I)
    (rs : ¬Touch P Q) (rw : ¬Touch P O) (ru : ¬Touch P I)
    (sw : ¬Touch Q O) (su : ¬Touch Q I) (wu : ¬Touch O I) : False := by
  have e : Packed R := fun X i Y b => m.maximum.2.1 X (a i) Y (a b)
  have f := r.more tr
  have z := (s.more ts).more rs
  have q := ((w.more tw).more rw).more sw
  have h := (((u.more tu).more ru).more su).more wu
  have pk := ((((e.add t.free).add f.free).add z.free).add q.free).add h.free
  have ne := m.maximum.2.2 _ (insert_subset i (insert_subset n
    (insert_subset l (insert_subset k (insert_subset j (a.trans m.maximum.1)))))) pk
  rw [h.card,q.card,z.card,f.card,t.card] at ne
  omega

end Sauer.Rigidity
