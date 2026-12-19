import DobOrdinary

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

def ListedBase (R G : Family α) (U : Finset α) (C : Family α) : Prop :=
  ∃ d e f, Spine R G U d e f ∧ U.erase d ∈ C

theorem ListedBase.covers (p : ListedBase R G U C) : Pays C U := by
  obtain ⟨_,_,_,_,h⟩ := p
  exact ⟨_,h,erase_subset _ _⟩

theorem ListedBase.single (p : ListedBase R G U C) (m : Data R G)
    (t : T ∈ G) (r : T ∉ R) (j : Touch U T) (n : ¬Pays C T) : Single R G T U := by
  obtain ⟨d,e,f,q,i⟩ := p
  obtain ⟨b,x,o⟩ := m.outside q.row t r j
  have g : d ≠ b := by
    rintro rfl
    exact n ⟨_,i,by rw [o.eq];exact subset_insert _ _⟩
  by_cases z : x = e
  · exact ⟨_,q.right.pr,apart q.right.own o g (fun h => q.diff (h.trans z).symm)⟩
  exact ⟨_,q.left.pr,apart q.left.own o g (Ne.symm z)⟩

theorem Spine.last (p : Spine R G U d e f) (o : Owner U T b e) (j : d ≠ b)
    (v : ¬Two R G T U) (l : Private R G U P) (k : ¬Touch P T) :
    ∃ Q, Private R G U Q ∧ Owner T Q d b ∧ Bent T P e b f d := by
  obtain ⟨c,z⟩ := crossing p.left p.right p.diff o j
  have eq : P = insert f (U.erase d) := by
    by_contra x
    exact v ⟨_,_,l,k,p.right.pr,z.away,x⟩
  exact ⟨_,p.left.pr,c,eq.symm ▸ z⟩

theorem ListedBase.turn (p : ListedBase R G U C) (m : Data R G)
    (t : T ∈ G) (r : T ∉ R) (j : Touch U T) (n : ¬Pays C T)
    (v : ¬Two R G T U) (l : Private R G U P) (k : ¬Touch P T) :
    ∃ d b e f Q, Owner T U e b ∧ Private R G U Q ∧ Owner T Q d b ∧ Bent T P e b f d := by
  obtain ⟨d,e,f,q,i⟩ := p
  obtain ⟨b,x,o⟩ := m.outside q.row t r j
  have g : d ≠ b := by
    rintro rfl
    exact n ⟨_,i,by rw [o.eq];exact subset_insert _ _⟩
  by_cases z : e = x
  · subst x
    obtain ⟨Q,h,w,y⟩ := q.last o g v l k
    exact ⟨_,_,_,_,Q,back o,h,w,y⟩
  have z' : f = x := Classical.byContradiction fun c =>
    v (pair_clear q.left q.right q.diff o g z c)
  subst x
  obtain ⟨Q,h,w,y⟩ := q.flip.last o g v l k
  exact ⟨_,_,_,_,Q,back o,h,w,y⟩

end Sauer.Rigidity
