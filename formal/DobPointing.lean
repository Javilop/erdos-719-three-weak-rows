import DobHidden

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

structure Pointer (R G : Family α) (T U P : Finset α) (h a b : α) : Prop where
  row : U ∈ R
  mark : b ∈ marks R G U
  priv : Private R G U P
  data : ∃ x, Owner T U a x ∧ Bent T P a x h b

theorem Pointer.avoids (p : Pointer R G T U P h a b) : ¬Touch P T := by
  obtain ⟨_,_,u⟩ := p.data
  exact u.away

theorem Pointer.different (p : Pointer R G T U P h a b)
    (q : Pointer R G T V Q h i j) (m : Data R G) (v : U ≠ V) : a ≠ i := by
  obtain ⟨_,f,_⟩ := p.data
  obtain ⟨_,g,_⟩ := q.data
  rintro rfl
  exact v (m.maximum.2.1 _ p.row _ q.row (f.hole_inj g))

theorem Pointer.same (p : Pointer R G T U P h a b)
    (q : Pointer R G T U Q h i j) : a = i := by
  obtain ⟨_,f,_⟩ := p.data
  obtain ⟨_,g,_⟩ := q.data
  exact Classical.byContradiction fun n => f.not_hole (g.mem.mpr (.inr ⟨n,f.hole⟩))

theorem Pointer.clash (p : Pointer R G T U P h a b)
    (q : Pointer R G T V Q h i j) (m : Data R G) (v : U ≠ V) (w : Touch P Q) :
    b = i ∧ j = a := by
  obtain ⟨x,f,r⟩ := p.data
  obtain ⟨y,g,s⟩ := q.data
  have n : x ≠ y := by
    rintro rfl
    exact v (m.maximum.2.1 _ p.row _ q.row (f.new_inj g))
  rcases r.clash s f g (p.different q m v) n
    (fun z => v (p.priv.only _ q.row z).symm) (fun z => v (q.priv.only _ p.row z)) w with
    ⟨_,f⟩|⟨k,_⟩
  · exact f
  exact (s.yx k).elim

theorem member_tip (j : V ∈ classAt M F tip T (.some h)) : tip V = h := by
  classical
  have k := (on_class.mp j).2
  unfold code at k
  split_ifs at k
  · exact Option.some.inj k

theorem Hidden.edge (z : Hidden R G tip T) (m : Tops R G tip)
    (j : V ∈ classAt R G tip T (.some h)) :
    ∃ a x, Owner T V a x ∧ h ∉ T := by
  obtain ⟨a,x,o,n⟩ := m.external (on_class.mp j).1 z.1 z.notin z.tag (z.out m.toData)
  refine ⟨x,a,back o,?_⟩
  rw [← member_tip j]
  intro y
  exact (o.mem.mp y).elim n.symm
    (fun t => (m.top _ (in_contact.mp (on_class.mp j).1).1).out t.2)

theorem Tops.aim (m : Tops R G tip)
    (j : V ∈ classAt R G tip T (.some h)) (o : Owner T V a x)
    (f : h ∉ T) (k : b ∈ marks R G V) (t : b ∈ T) :
    ∃ P, Pointer R G T V P h a b := by
  have i := (in_contact.mp (on_class.mp j).1).1
  have l : h ∉ V := member_tip j ▸ (m.top _ i).out
  have e : b ≠ a := fun g => o.not_hole (g ▸ mark_sub k)
  have bd : b ≠ x := fun g => o.new (g ▸ t)
  have g : h ≠ x := fun w => l (w.symm ▸ o.fresh)
  refine ⟨insert h (V.erase b),i,k,?_,x,o,o.hole,t,e,o.new,f,g,?_⟩
  · rw [← member_tip j];exact (m.top _ i).atMark _ k
  intro i
  simp only [mem_insert,mem_erase,o.mem]
  grind

end Sauer.Rigidity
