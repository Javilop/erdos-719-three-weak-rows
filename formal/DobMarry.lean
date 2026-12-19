import DobBargain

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

theorem Spine.no_alarm (p : Spine R G V d e f) (m : Data R G)
    (j : b ∈ V.erase d) (v : ¬Offender R G V d b e f)
    (t : T ∈ G) (r : T ∉ R) (o : Owner V T b x) : Ready R G T V := by
  have n := (mem_erase.mp j).1.symm
  by_cases a : e = x
  · subst x
    exact .inr (Classical.byContradiction fun h => v
      (blocked m.maximum m.uniform p.row t r p.left p.right p.diff o n h))
  by_cases k : f = x
  · subst x
    exact .inr (Classical.byContradiction fun h => v
      (blocked m.maximum m.uniform p.row t r p.right p.left p.diff.symm o n h).symm)
  exact .inl (pair_clear p.left p.right p.diff o n a k)

theorem Spine.alarm (p : Spine R G V d e f) (m : Data R G) (v : ¬Economy R G V)
    (j : a ∈ V.erase d) : ∃ b ∈ V.erase d, b ≠ a ∧ Offender R G V d b e f := by
  by_contra! h
  apply v
  refine ⟨{V.erase d,V.erase a},?_,⟨⟨_,mem_insert_self _ _,erase_subset _ _⟩,?_⟩,card_le_two⟩
  · intro T i
    rcases mem_insert.mp i with rfl|e
    · exact m.short p.row p.left.old
    rw [mem_singleton.mp e]
    exact m.short p.row (mem_erase.mp j).2
  intro T t n q u
  obtain ⟨b,x,o⟩ := m.outside p.row t n q
  have l : b ∈ V.erase d := by
    refine mem_erase.mpr ⟨?_,o.hole⟩
    rintro rfl
    exact u ⟨_,mem_insert_self _ _,by rw [o.eq];exact subset_insert _ _⟩
  have k : b ≠ a := by
    rintro rfl
    exact u ⟨_,mem_insert_of_mem (mem_singleton_self _),by rw [o.eq];exact subset_insert _ _⟩
  exact p.no_alarm m l (h _ l k) t n o

theorem Spine.marry (p : Spine R G V d e f) (m : Data R G) (v : ¬Economy R G V) :
    ∃ W ∈ R, ∃ b c, Help R G V W d b c e f := by
  obtain ⟨a,j⟩ := card_pos.mp
    (show 0 < (V.erase d).card from (m.short p.row p.left.old).symm ▸ (by decide : 0 < 3))
  obtain ⟨b,i,_,W,u,x,k,n,q,h⟩ := p.alarm m v j
  obtain ⟨c,l,f',Y,w,y,t,_,s,g⟩ := p.alarm m v i
  have r := m.share u w (three_tips p.left p.right p.diff)
    (square_tips p.left q i k) (square_tips p.left s l t)
  subst Y
  have z : c = x := Classical.byContradiction fun a =>
    g.add ((q c).mpr (.inr (.inr ⟨(mem_erase.mp l).2,f',a⟩)))
  subst x
  exact ⟨_,u,_,_,p.left,p.right,p.diff,i,k,n,q,h,g⟩

end Sauer.Rigidity
