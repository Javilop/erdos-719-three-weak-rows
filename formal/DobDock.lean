import DobForkExtra

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Rigidity
open Sauer.Exchanges Sauer.Exchanges.Triples
variable {α : Type*} [DecidableEq α]
variable {F M J K C D G L N R X Y Z : Family α}
variable {U V W H S A B T P Q E I O D' Z' A' B' V' W' L' Y' : Finset α}
variable {a b d e f h i j x y z u v t w p q r s c o g a' b' d' y' : α}
variable {l k n : ℕ} {tip : Finset α → α}

theorem Data.replace_four (m : Data M F) (a : R ⊆ M) (b : M.card ≤ R.card + 3)
    (j : T ∈ F) (k : P ∈ F) (l : Q ∈ F) (n : O ∈ F)
    (t : Isolated R T) (r : Isolated R P) (s : Isolated R Q) (w : Isolated R O)
    (tr : ¬Touch T P) (ts : ¬Touch T Q) (tw : ¬Touch T O)
    (rs : ¬Touch P Q) (rw : ¬Touch P O)
    (sw : ¬Touch Q O) : False := by
  have e : Packed R := fun X i Y b => m.maximum.2.1 X (a i) Y (a b)
  have f := r.more tr
  have z := (s.more ts).more rs
  have q := ((w.more tw).more rw).more sw
  have pk := (((e.add t.free).add f.free).add z.free).add q.free
  have ne := m.maximum.2.2 _ (insert_subset n
    (insert_subset l (insert_subset k (insert_subset j (a.trans m.maximum.1))))) pk
  rw [q.card,z.card,f.card,t.card] at ne
  omega

structure Dock (E V : Finset α) (d g b e f x : α) : Prop where
  port : E.card ≤ 2
  boat : ((V.erase g).erase d).card ≤ 2
  no : ∀ i, i ∈ E → i ∉ V
  iv : b ∈ V
  dv : d ∈ V
  neq : b ≠ d
  ev : e ∉ V
  fv : f ∉ V
  fr : f ∉ E
  ex : e ≠ f
  xi : x ∈ E

theorem Dock.sep01 (p : Dock E V d g b e f x)
    (k : (insert b (insert e E)).card = 4) : ¬Touch (insert b (insert e E)) (insert x (V.erase g)) := by
  refine apart_small k (S := {x,b}) card_le_two ?_
  rcases p with ⟨_,_,a,l,o,u,w,r,q,n,z⟩
  intro t h
  simp only [mem_inter, mem_insert, mem_erase, mem_singleton] at h ⊢
  grind

theorem Dock.sep02 (p : Dock E V d g b e f x)
    (k : (insert b (insert e E)).card = 4) : ¬Touch (insert b (insert e E)) (insert d (insert f E)) := by
  refine apart_small k (S := E) p.port ?_
  rcases p with ⟨_,_,a,l,o,u,w,r,q,n,z⟩
  intro t h
  simp only [mem_inter, mem_insert] at h ⊢
  grind

theorem Dock.sep03 (p : Dock E V d g b e f x)
    (k : (insert b (insert e E)).card = 4) : ¬Touch (insert b (insert e E)) (insert f (V.erase d)) := by
  refine apart_small k (S := {b,e}) card_le_two ?_
  rcases p with ⟨_,_,a,l,o,u,w,r,q,n,z⟩
  intro t h
  simp only [mem_inter, mem_insert, mem_erase, mem_singleton] at h ⊢
  grind

theorem Dock.sep12 (p : Dock E V d g b e f x)
    (k : (insert x (V.erase g)).card = 4) : ¬Touch (insert x (V.erase g)) (insert d (insert f E)) := by
  refine apart_small k (S := {x,d}) card_le_two ?_
  rcases p with ⟨_,_,a,l,o,u,w,r,q,n,z⟩
  intro t h
  simp only [mem_inter, mem_insert, mem_erase, mem_singleton] at h ⊢
  grind

theorem Dock.sep13 (p : Dock E V d g b e f x)
    (k : (insert x (V.erase g)).card = 4) : ¬Touch (insert x (V.erase g)) (insert f (V.erase d)) := by
  refine apart_small k (S := (V.erase g).erase d) p.boat ?_
  rcases p with ⟨_,_,a,l,o,u,w,r,q,n,z⟩
  intro t h
  simp only [mem_inter, mem_insert, mem_erase] at h ⊢
  grind

theorem Dock.sep23 (p : Dock E V d g b e f x)
    (k : (insert d (insert f E)).card = 4) : ¬Touch (insert d (insert f E)) (insert f (V.erase d)) := by
  refine apart_small k (S := {f,d}) card_le_two ?_
  rcases p with ⟨_,_,a,l,o,u,w,r,q,n,z⟩
  intro t h
  simp only [mem_inter, mem_insert, mem_erase, mem_singleton] at h ⊢
  grind

end Sauer.Rigidity
