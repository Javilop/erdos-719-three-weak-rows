import DobDetourEscape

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

theorem Escape.lost (q : Escape R G tip V B d X T) (m : Tops R G tip) (n : B ≠ V) :
    ∃ b ∈ marks R G B, b ≠ d ∧ b ∉ V ∧ b ∉ T ∧ (B ∩ V).card = 2 := by
  obtain ⟨i,x,o,f⟩ := m.external q.b q.hidden.1 q.hidden.notin q.hidden.tag (q.hidden.out m.toData)
  obtain ⟨u,v⟩ := in_contact.mp q.v
  have y := (in_contact.mp q.b).1
  have k := (m.low y o f q.lossB).2
  have l := m.toData.joint_owner y u n q.hidden.1 v o
  exact ⟨i,k,fun h => o.not_hole (h.symm ▸ q.keep),l.away,o.not_hole,l.size⟩

theorem Aside.common (q : Aside R G tip V W A B) (m : Scarce R G tip) :
    B ∩ V = Core R G B := by
  have existsMark := q.link.target.dual
  obtain ⟨i,r⟩ := card_pos.mp (show 0 < (marks R G B).card from
    (by rw [show (marks R G B).card = 2 from existsMark];decide))
  have witness (d : α) (h : d ∈ marks R G B) :
      ∃ b ∈ marks R G B, b ≠ d ∧ b ∉ V ∧ (B ∩ V).card = 2 := by
    obtain ⟨T,k⟩ := q.escape m h (X := ∅) (fun _ x => (notMem_empty _ x).elim) (by simp)
    obtain ⟨b,v,w,a,_,z⟩ := k.lost m.toTops q.yv
    exact ⟨b,v,w,a,z⟩
  obtain ⟨_,_,_,_,e⟩ := witness i r
  refine eq_of_subset_of_card_le ?_ (by rw [e,q.link.target.core m.toData])
  intro d h
  obtain ⟨a,b⟩ := mem_inter.mp h
  refine mem_sdiff.mpr ⟨a,?_⟩
  intro u
  obtain ⟨d',v,_,x⟩ := twin q.link.target.dual u
  obtain ⟨b',j,n,k,_⟩ := witness d' v
  exact k ((x b' j n).symm ▸ b)

theorem Aside.sub (q : Aside R G tip V W A B) (m : Scarce R G tip) :
    Core R G B ⊆ V := by rw [← q.common m];exact inter_subset_right

theorem Aside.away (q : Aside R G tip V W A B) (m : Scarce R G tip) :
    Disjoint (marks R G B) V := by
  refine disjoint_left.mpr ?_
  intro i r y
  have t : i ∈ B ∩ V := mem_inter.mpr ⟨mark_sub r,y⟩
  rw [q.common m] at t
  exact (mem_sdiff.mp t).2 r

theorem Aside.forward (q : Aside R G tip V W A B) (m : Scarce R G tip)
    (u : Link R G tip B S) : S ≠ V ∧ S ≠ W := by
  constructor
  · intro j
    subst S
    exact u.far m.toTops q.eq.symm
  intro j
  subst S
  have f := q.loop.fro.pair m.toTops
  have n := q.loop.to.target.core m.toData
  have r : marks R G B ⊆ Core R G W := by
    intro i k
    refine mem_sdiff.mpr ⟨u.mark_sub k,?_⟩
    intro j
    rw [f] at j
    exact disjoint_left.mp (q.away m) k (mem_inter.mp j).2
  have e := eq_of_subset_of_card_le r
    (by rw [n];exact le_of_eq (Eq.symm q.link.target.dual))
  have v := q.loop.flip.next m.toTops
  rw [← e,q.eq] at v
  exact (m.top _ q.link.target.row).out (mark_sub v)

end Sauer.Rigidity
