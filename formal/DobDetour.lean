import DobMid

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

theorem Aside.triad (q : Aside R G tip V W A B) (m : Tops R G tip) :
    Triad R G V W A :=
  ⟨q.loop.to.source,q.loop.to.target,q.link.source,q.loop.to.diff m,q.xv.symm,q.xw.symm⟩

theorem Aside.receive (q : Aside R G tip V W A B) (m : Tops R G tip) (j : S ∈ R)
    (k : H ∈ requests R G tip {V,W,A} S) :
    (S = W ∧ H = proposal R G tip V) ∨ (S = V ∧ H = proposal R G tip W) ∨
      S = B ∧ H = proposal R G tip A := by
  obtain ⟨X,h,r,rfl⟩ := requested.mp k
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl
  · exact .inl ⟨q.loop.to.dest m j r,rfl⟩
  · exact .inr (.inl ⟨q.loop.fro.dest m j r,rfl⟩)
  exact .inr (.inr ⟨q.link.dest m j r,rfl⟩)

theorem Aside.one (q : Aside R G tip V W A B) (m : Tops R G tip) (j : S ∈ R) :
    (requests R G tip {V,W,A} S).card ≤ 1 := by
  apply card_le_one.mpr
  intro X i Y k
  have x := q.receive m j i
  have y := q.receive m j k
  have := q.yv
  have := q.yw
  have := q.loop.to.diff m
  grind

structure Shop (R G : Family α) (tip : Finset α → α) (V W A B : Finset α)
    (d : α) (X : Family α) (S : Finset α) (C : Family α) : Prop where
  local_cost : C.card + fee {V,W,A} S ≤ 3
  local_rule : LocalPurchase R G tip S (requests R G tip {V,W,A} S) C
  outside : S ∉ ({V,W,A} : Family α) → Honest G tip S C
  keeps : S = B → B.erase d ∈ C
  other : ¬Dual R G S → clauses X tip S ⊆ C

theorem Aside.supply (q : Aside R G tip V W A B) (m : Tops R G tip)
    (d : i ∈ marks R G B) (x : Uniform 3 X) (k : X.card ≤ 2) (j : S ∈ R) :
    ∃ C, Shop R G tip V W A B i X S C := by
  have send := (q.triad m).all
  let D : Family α := {V,W,A}
  have known : Prescribed S (requests R G tip D S) := by
    refine ⟨?_,?_,(q.one m j).trans (by decide)⟩
    · intro Z h
      obtain ⟨U,u,_,rfl⟩ := requested.mp h
      exact m.proposal_card (send.rows u) (send.dual _ u)
    intro Z h
    obtain ⟨U,_,t,rfl⟩ := requested.mp h
    exact t.2
  by_cases a : S ∈ D
  · obtain ⟨C,c,b⟩ := m.sender j (send.dual _ a) known (q.one m j)
    have g : B ∉ D := by simp [D,q.yv,q.yw,(q.link.diff m).symm]
    refine ⟨C,?_,c,fun e => (e a).elim,fun h => (g (h ▸ a)).elim,fun e => (e (send.dual _ a)).elim⟩
    change C.card + fee D S ≤ 3
    rw [fee,if_pos a];omega
  have g : ∀ H ∈ requests R G tip D S, S = B := by
    intro H h
    have := q.receive m j h
    simp only [D,mem_insert,mem_singleton,not_or] at a
    grind
  have buy (Z : Family α) (p : Prescribed (insert (tip S) S) Z)
      (u : requests R G tip D S ⊆ Z)
      (r : requests R G tip D S = ∅ → Dual R G S → Spent R G S Z)
      (v : S = B → B.erase i ∈ Z) (w : ¬Dual R G S → clauses X tip S ⊆ Z) :
      ∃ C, Shop R G tip V W A B i X S C := by
    obtain ⟨C,c,l,t,y⟩ := prescribed_all (m.toData.size j) (m.top _ j).out p
    have h : Honest G tip S C := fun _ a b => t _ (m.uniform _ a) b
    refine ⟨C,?_,⟨c,u.trans l,fun e b _ z => l (r e b _ z),fun _ a b => .inl (h _ a b)⟩,
      fun _ => h,fun e => l (v e),fun e => (w e).trans l⟩
    change C.card + fee D S ≤ 3
    simpa [fee,a] using y
  by_cases h : S = B
  · subst S
    let Z : Family α := {proposal R G tip A,B.erase i}
    have p : Prescribed B Z := by
      refine ⟨?_,?_,card_le_two⟩
      · intro P t
        rcases mem_insert.mp t with rfl|t
        · exact m.proposal_card q.link.source.row q.link.source.dual
        rw [mem_singleton.mp t];exact m.toData.short j (mark_sub d)
      intro P t
      rcases mem_insert.mp t with rfl|t
      · exact q.link.arrow.2
      rw [mem_singleton.mp t];exact erase_subset _ _
    have seen : proposal R G tip A ∈ requests R G tip D B :=
      requested.mpr ⟨A,by simp [D],q.link.arrow,rfl⟩
    refine buy Z (p.up (subset_insert _ _)) ?_
      (fun l => (notMem_empty _ (l ▸ seen : proposal R G tip A ∈ ∅)).elim)
      (fun _ => by simp [Z]) (fun e => (e q.link.target.dual).elim)
    intro P z
    rw [card_le_one.mp (q.one m j) _ z _ seen]
    exact mem_insert_self _ _
  have no : requests R G tip D S = ∅ :=
    eq_empty_of_forall_notMem fun H u => h (g H u)
  by_cases b : Dual R G S
  · exact buy _ ((m.toData.stamped_list j b).up (subset_insert _ _))
      (by rw [no];exact empty_subset _) (fun _ _ _ l => stamped_mark l)
      (fun e => (h e).elim) (fun u => (u b).elim)
  have f : Prescribed (insert (tip S) S) (clauses X tip S) :=
    ⟨fun _ i => x _ (mem_clauses.mp i).1,fun _ i => (mem_clauses.mp i).2,
      (card_filter_le _ _).trans k⟩
  exact buy _ f (by rw [no];exact empty_subset _) (fun _ u => (b u).elim)
    (fun e => (h e).elim) (fun _ => Subset.rfl)

end Sauer.Rigidity
