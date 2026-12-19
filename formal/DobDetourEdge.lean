import DobDetourCorner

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

theorem Aligned.not_dual (q : Aligned R G tip V W A B) (m : Scarce R G tip)
    (u : d ∈ marks R G A) (v : x ∈ marks R G V) (j : S ∈ others R V A)
    (r : Touch S (insert x (insert d (Core R G V)))) : ¬ Dual R G S := by
  intro t
  rcases q.other m j t with f|⟨g,k⟩
  · have s : Core R G V ⊆ insert x (insert d (Core R G V)) :=
      (subset_insert _ _).trans (subset_insert _ _)
    have h : (Core R G V).card ≤ 1 := card_le_one.mpr (fun _ i _ j =>
      r.symm.unique (s i) (disjoint_left.mp f i) (s j) (disjoint_left.mp f j))
    rw [q.first.to.source.core m.toData] at h
    omega
  have l := r.symm.unique (mem_insert_self _ _) (disjoint_left.mp g v)
    (mem_insert_of_mem (mem_insert_self _ _)) (disjoint_left.mp k u)
  exact disjoint_left.mp (q.corner m).both v (l.symm ▸ u)

theorem Aligned.edge (q : Aligned R G tip V W A B) (m : Scarce R G tip)
    (u : d ∈ marks R G A) :
    ∃ x ∈ marks R G V, Corner G (others R V A) (Core R G V) x d := by
  by_contra! h
  let T (x : α) := insert x (insert d (Core R G V))
  let J := (marks R G V).filter fun x => T x ∈ G
  have label (x) (i : x ∈ J) : ∃ L : Finset α, L.card = 3 ∧ L ⊆ T x ∧
      ∃ S ∈ R, ¬Dual R G S ∧ L ⊆ S := by
    obtain ⟨v,t⟩ := mem_filter.mp i
    have e : ∃ S ∈ others R V A, Touch S (T x) := by
      by_contra! f
      exact h x v ⟨t,⟨f⟩⟩
    obtain ⟨S,j,r⟩ := e
    have w := (Rigidity.other.mp j).1
    obtain ⟨L,c,y,b⟩ := r.common (m.toData.size w)
    exact ⟨L,c,b,S,w,q.not_dual m u v j r,y⟩
  choose! L c y k using label
  let X := J.image L
  have v : Uniform 3 X := by
    intro S i;obtain ⟨x,j,rfl⟩ := mem_image.mp i;exact c _ j
  have n : X.card ≤ 2 := card_image_le.trans ((card_filter_le _ _).trans (le_of_eq q.first.to.source.dual))
  obtain ⟨P,p⟩ := q.aside.escape m u v n
  obtain ⟨x,i,rfl⟩ := q.shadow m u p
  have xj : x ∈ J := mem_filter.mpr ⟨i,p.hidden.1⟩
  obtain ⟨S,j,r,a⟩ := k x xj
  exact p.avoid S j r (L x) (mem_image_of_mem _ xj) a (y x xj)

end Sauer.Rigidity
