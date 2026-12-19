import DobPlan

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

theorem Ordinary.five (m : Ordinary M F tip U) : (insert (tip U) U).card = 5 := by
  rw [card_insert_of_notMem m.top.out,m.toData.size m.row]

theorem Ordinary.in_top (m : Ordinary M F tip U) (t : T ∈ F)
    (a : T ⊆ insert (tip U) U) : T = U ∨ ∃ d, Owner U T d (tip U) := by
  obtain ⟨d,w,rfl⟩ := one_less m.five (m.uniform _ t) a
  rcases mem_insert.mp w with h|j
  · subst d
    exact .inl (erase_insert m.top.out)
  have l := m.top.out
  exact .inr ⟨d,j,l,by ext x; simp only [mem_insert,mem_erase];grind⟩

theorem Ordinary.proposal_card (m : Ordinary M F tip U) (z : Dual M F U) :
    (proposal M F tip U).card = 3 := by
  rw [proposal,card_insert_of_notMem (fun a => m.top.out (mark_sub a))]
  exact congrArg Nat.succ z

theorem Ordinary.not_extra (m : Ordinary M F tip U) (n : (marks M F U).card = 3)
    (k : Extra M F tip U T) : False := by
  obtain ⟨t,d,g,o⟩ := k
  exact last m.maximum m.uniform m.row m.top t (m.toData.off_row m.row t o)
    (m.toData.owner_touch m.row t o) o g n

theorem Ordinary.open_arrow (m : Ordinary M F tip U) (k : Extra M F tip U T) :
    ∃ V ∈ M, Arrow M F tip U V := by
  obtain ⟨t,d,n,o⟩ := k
  have nt := m.toData.off_row m.row t o
  have ht := m.toData.owner_touch m.row t o
  obtain ⟨V,j,l,e⟩ : ∃ V ∈ M, Touch V T ∧ V ≠ U := by
    by_contra! h
    exact n (marked.mpr ⟨o.hole,T,⟨t,nt,ht,h⟩,o.not_hole⟩)
  obtain ⟨b,x,g⟩ := owner_coords ((m.toData.size j).trans (m.uniform _ t).symm)
    l (fun s => nt (s ▸ j))
  refine ⟨V,j,⟨T,t,d,n,o⟩,?_⟩
  have neq : b ≠ tip U := by
    rintro rfl
    exact e (m.maximum.2.1 _ j _ m.row (g.hole_inj (back o)))
  have out : b ∉ marks M F U := by
    intro mb
    obtain ⟨P,p,h⟩ := m.top.get mb
    apply e (p.only _ j ?_)
    refine touching_face ((m.toData.size j).trans (m.uniform _ p.mem).symm)
      (C := T.erase b) ?_ (by rw [g.eq];exact subset_insert _ _) ?_
    · rw [card_erase_of_mem g.hole,m.uniform _ t,m.toData.size j]
    intro a ha
    simp only [mem_erase,o.mem] at ha
    rw [h.mem]
    grind
  have q : proposal M F tip U ⊆ T := proposed ⟨t,d,n,o⟩
  exact fun a f => g.mem.mpr (.inr ⟨fun h =>
    (mem_insert.mp (show b ∈ proposal M F tip U from h ▸ f)).elim neq out,q f⟩)

theorem Ordinary.discount (m : Ordinary M F tip U) (l : (marks M F U).card ≤ 3)
    (n : ∀ T, ¬Extra M F tip U T) : Discount F tip U := by
  let A := insert (tip U) (marks M F U)
  have z : A ⊆ insert (tip U) U := insert_subset_insert _ mark_sub
  obtain ⟨C,c,h,s⟩ := top_cover (m.toData.size m.row) m.top.out z
  have f : A.card ≤ (marks M F U).card + 1 := card_insert_le _ _
  refine ⟨C,c,?_,by omega⟩
  intro T t u
  rcases m.in_top t u with e|⟨d,o⟩
  · subst T
    have g := h (tip U) (mem_insert_self _ _)
    rw [erase_insert m.top.out] at g
    exact g
  have a : d ∈ marks M F U := Classical.byContradiction fun k => n T ⟨t,d,k,o⟩
  exact (slice o) ▸ h d (mem_insert_of_mem a)

theorem Ordinary.middle (m : Ordinary M F tip U) (a : Middle M F U) :
    Discount F tip U :=
  m.discount (le_of_eq a) (fun _ => m.not_extra a)

theorem Ordinary.ordinary (m : Ordinary M F tip U) :
    ∃ C : Family α, Uniform 3 C ∧ C.card ≤ 3 ∧ Honest F tip U C ∧
        (Dual M F U → Spent M F U C) := by
  by_cases d : Dual M F U
  · obtain ⟨C,c,k,h,q⟩ := prescribed_all (m.toData.size m.row) m.top.out
      ((m.toData.stamped_list m.row d).up (subset_insert _ _))
    exact ⟨C,c,q,fun _ t v => h _ (m.uniform _ t) v,fun _ _ z => k (stamped_mark z)⟩
  obtain ⟨C,c,_,h,q⟩ := prescribed_all (m.toData.size m.row) m.top.out (no_requests _)
  exact ⟨C,c,q,fun _ t v => h _ (m.uniform _ t) v,fun z => (d z).elim⟩

theorem Ordinary.offer (m : Ordinary M F tip U) (d : Dual M F U)
    (h : ∀ T, Extra M F tip U T → proposal M F tip U ∈ C) :
    Honest F tip U (C ∪ stamped M F U) := by
  intro T t u
  rcases m.in_top t u with rfl|⟨a,o⟩
  · obtain ⟨a,k⟩ := card_pos.mp
      (show 0 < (marks M F T).card by rw [show (marks M F T).card = 2 from d];decide)
    exact ⟨_,mem_union_right _ (stamped_mark k),erase_subset _ _⟩
  by_cases v : a ∈ marks M F U
  · exact ⟨_,mem_union_right _ (stamped_mark v),by rw [o.eq]; exact subset_insert _ _⟩
  have x : Extra M F tip U T := ⟨t,a,v,o⟩
  exact ⟨_,mem_union_left _ (h _ x),proposed x⟩

end Sauer.Rigidity
