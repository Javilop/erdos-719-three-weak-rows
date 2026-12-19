import DobGuard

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

theorem Hidden.compatible (z : Hidden R G tip T) (m : Tops R G tip)
    (n : V ≠ W) (p : Pointer R G T V P h a c) (q : Pointer R G T W Q h b d)
    (f : ∀ L ∈ classAt R G tip T (.some h), L ≠ V → L ≠ W → FullRow R G L)
    (r : ¬(c = b ∧ d = a)) : Compatible R G (classAt R G tip T (.some h)) T := by
  let D := classAt R G tip T (.some h)
  have pick (i : ↥D) : ∃ S u v, Pointer R G T i.1 S h u v ∧ Mapped a b c d u v := by
    by_cases v : i.1 = V
    · exact ⟨P,a,c,v.symm ▸ p,.inl ⟨rfl,rfl⟩⟩
    by_cases w : i.1 = W
    · exact ⟨Q,b,d,w.symm ▸ q,.inr (.inl ⟨rfl,rfl⟩)⟩
    have e := (in_contact.mp (on_class.mp i.2).1).1
    obtain ⟨u,x,o,y⟩ := z.edge m i.2
    have k := mark_full m.toData e (f _ i.2 v w)
    obtain ⟨_,j,_⟩ := p.data
    obtain ⟨_,l,_⟩ := q.data
    have va : u ≠ a := by
      rintro rfl
      exact v (m.maximum.2.1 _ e _ p.row (o.hole_inj j))
    have wb : u ≠ b := by
      rintro rfl
      exact w (m.maximum.2.1 _ e _ q.row (o.hole_inj l))
    obtain ⟨s,t,b₀,m'⟩ := guards_pick (m.uniform _ z.1) j.hole l.hole
      (p.different q m.toData n) va wb c d
    have sm : s ∈ marks R G i.1 := k.symm ▸ o.mem.mpr (.inr ⟨b₀,t⟩)
    obtain ⟨S,j'⟩ := m.aim i.2 o y sm t
    exact ⟨S,u,s,j',.inr (.inr ⟨va,wb,m'⟩)⟩
  choose P u v c₁ c₂ using pick
  refine ⟨P,fun i => ⟨(c₁ i).priv,(c₁ i).avoids⟩,?_⟩
  intro i j k t
  have ne : i.1 ≠ j.1 := fun e => k (Subtype.ext e)
  obtain ⟨x,y⟩ := (c₁ i).clash (c₁ j) m.toData ne t
  have a₀ := c₂ i
  have b₀ := c₂ j
  rw [x] at a₀
  rw [y] at b₀
  exact Mapped.compatible r a₀ b₀ ((c₁ i).different (c₁ j) m.toData ne)

theorem Hidden.pointer (z : Hidden R G tip T) (m : Tops R G tip)
    (j : V ∈ classAt R G tip T (.some h)) (l : ¬Two R G T V) :
    ∃ a b x P, Owner T V a x ∧ marks R G V = {x,b} ∧ Pointer R G T V P h a b := by
  obtain ⟨a,x,o,k⟩ := z.edge m j
  have n : a ≠ tip V := by rw [member_tip j];exact fun e => k (e ▸ o.hole)
  obtain ⟨r,f⟩ := m.low (in_contact.mp (on_class.mp j).1).1 (back o) n l
  obtain ⟨b,v,e,_⟩ := twin r f
  have t := ((o.mem.mp (mark_sub v)).resolve_left e).2
  obtain ⟨P,p⟩ := m.aim j o k v t
  have u : ({x,b} : Finset α) = marks R G V := eq_of_subset_of_card_le
    (insert_subset f (singleton_subset_iff.mpr v)) (by rw [card_pair e.symm];exact le_of_eq r)
  exact ⟨a,b,x,P,o,u.symm,p⟩

end Sauer.Rigidity
