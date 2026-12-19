import DobFull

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

structure Peers (R G : Family α) (tip : Finset α → α) (V W : Finset α) : Prop where
  left : V ∈ R
  right : W ∈ R
  distinct : V ≠ W
  small : Dual R G V
  other : Dual R G W
  eq : tip V = tip W

structure CornerPair (R G : Family α) (tip : Finset α → α) (V W : Finset α) :
    Prop extends Peers R G tip V W where
  first : V = (V ∩ W) ∪ marks R G V
  second : W = (V ∩ W) ∪ marks R G W
  core : (V ∩ W).card = 2
  va : Disjoint (V ∩ W) (marks R G V)
  wb : Disjoint (V ∩ W) (marks R G W)
  both : Disjoint (marks R G V) (marks R G W)

def AtCorner (R G : Family α) (V W T : Finset α) : Prop :=
  ∃ x ∈ marks R G V, ∃ y ∈ marks R G W, T = insert x (insert y (V ∩ W))

theorem AtCorner.flip (u : AtCorner R G V W T) : AtCorner R G W V T := by
  obtain ⟨x,i,y,j,rfl⟩ := u
  exact ⟨y,j,x,i,by rw [inter_comm,insert_comm]⟩

theorem Peers.flip (q : Peers R G tip V W) : Peers R G tip W V :=
  ⟨q.right,q.left,q.distinct.symm,q.other,q.small,q.eq.symm⟩

theorem CornerPair.rect (z : CornerPair R G tip V W) (m : Tops R G tip)
    (u : ∀ T, Hidden R G tip T → AtCorner R G V W T) :
    Rect R G tip V W (V ∩ W) (marks R G V) (marks R G W) (tip V) := by
  refine ⟨m,z.left,z.right,z.distinct,z.first,z.second,rfl,rfl,rfl,z.eq.symm,
    z.core,z.small,z.other,z.va,z.wb,z.both,?_⟩
  intro T t
  by_cases k : ∃ L ∈ R, T ⊆ insert (tip L) L
  · exact .inl k
  exact .inr (u _ ⟨t,fun _ i j => k ⟨_,i,j⟩⟩)

theorem Peers.sides (z : Peers R G tip V W) (m : Tops R G tip)
    (u : Owner T V a x) (v : Owner T W b y)
    (k : marks R G V = {x,b}) : V = (V ∩ W) ∪ marks R G V ∧
      Disjoint (V ∩ W) (marks R G V) := by
  have n : x ≠ y := by rintro rfl;exact z.distinct (m.maximum.2.1 _ z.left _ z.right (u.new_inj v))
  have g : x ∉ W := fun w => (v.mem.mp w).elim n (fun j => u.new j.2)
  have f : V ⊆ (V ∩ W) ∪ marks R G V := by
    intro i j
    rw [k,mem_union,mem_inter,mem_insert,mem_singleton,v.mem]
    have := u.mem.mp j
    grind
  refine ⟨Subset.antisymm f (union_subset inter_subset_left mark_sub),disjoint_left.mpr ?_⟩
  intro i j l
  rw [k,mem_insert,mem_singleton] at l
  rcases l with rfl|rfl
  · exact g (mem_inter.mp j).2
  exact v.not_hole (mem_inter.mp j).2

theorem Peers.crisscross (z : Peers R G tip V W) (m : Tops R G tip)
    (u : Owner T V a x) (v : Owner T W b y)
    (k : marks R G V = {x,b}) (l : marks R G W = {y,a}) :
    CornerPair R G tip V W ∧ AtCorner R G V W T := by
  obtain ⟨e,g⟩ := z.sides m u v k
  obtain ⟨f,r⟩ := z.flip.sides m v u l
  rw [inter_comm W V] at f r
  have size := m.toData.size z.left
  have s : (V ∩ W).card = 2 := by
    calc
      _ = ((V ∩ W) ∪ marks R G V).card - (marks R G V).card := by rw [card_union_of_disjoint g];omega
      _ = 2 := by rw [← e,size,show (marks R G V).card = 2 from z.small]
  refine ⟨⟨z,e,f,s,g,r,disjoint_left.mpr ?_⟩,b,?_,a,?_,?_⟩
  · exact fun _ m n => disjoint_left.mp g (mem_inter.mpr ⟨mark_sub m,mark_sub n⟩) m
  · rw [k];simp
  · rw [l];simp
  ext i
  simp only [mem_insert,mem_inter,u.mem,v.mem]
  have := u.hole
  have := v.hole
  have := u.new
  have := v.new
  have ne : x ≠ y := by rintro rfl;exact z.distinct (m.maximum.2.1 _ z.left _ z.right (u.new_inj v))
  grind

end Sauer.Rigidity
