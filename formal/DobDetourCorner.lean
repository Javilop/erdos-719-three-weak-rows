import DobDetourSets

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

theorem Aligned.shadow (q : Aligned R G tip V W A B) (m : Scarce R G tip)
    (u : d ∈ marks R G A) (t : Escape R G tip V A d X T) :
    ∃ x ∈ marks R G V, T = insert x (insert d (Core R G V)) := by
  obtain ⟨a,y,o,r⟩ := m.toTops.external t.v t.hidden.1 t.hidden.notin t.hidden.tag
    (t.hidden.out m.toData)
  have f := (m.toTops.low q.first.to.source.row o r t.lossV).2
  obtain ⟨x,i,k,_⟩ := twin q.first.to.source.dual f
  have b : x ∈ T := o.mem.mpr (.inr ⟨k,mark_sub i⟩)
  have c : Core R G V ⊆ T := by
    intro w j
    obtain ⟨g,e⟩ := mem_sdiff.mp j
    exact o.mem.mpr (.inr ⟨fun h => e (h.symm ▸ f),g⟩)
  have n : x ∉ insert d (Core R G V) := by
    intro p
    rcases mem_insert.mp p with rfl|e
    · exact disjoint_left.mp (q.corner m).both i u
    exact (mem_sdiff.mp e).2 i
  have e : d ∉ Core R G V := by
    rw [q.same m]
    exact fun j => (mem_sdiff.mp j).2 u
  exact ⟨x,i,(eq_of_subset_of_card_le (insert_subset b (insert_subset t.keep c))
    (by rw [card_insert_of_notMem n,card_insert_of_notMem e,q.first.to.source.core m.toData,
      m.uniform _ t.hidden.1])).symm⟩

theorem Aligned.other (q : Aligned R G tip V W A B) (m : Scarce R G tip)
    (i : S ∈ others R V A) (t : Dual R G S) :
    Disjoint (Core R G V) S ∨
      Disjoint (marks R G V) S ∧ Disjoint (marks R G A) S := by
  obtain ⟨j,v,a⟩ := Rigidity.other.mp i
  have f : Disjoint (Core R G V) W :=
    disjoint_left.mpr fun _ x w => (mem_sdiff.mp x).2
      ((q.first.to.pair m.toTops).symm ▸ mem_inter.mpr ⟨(mem_sdiff.mp x).1,w⟩)
  have g : Disjoint (Core R G V) B := by
    rw [q.same m]
    exact disjoint_left.mpr fun _ x w => (mem_sdiff.mp x).2
      ((q.second.to.pair m.toTops).symm ▸ mem_inter.mpr ⟨(mem_sdiff.mp x).1,w⟩)
  by_cases w : S = W
  · subst S;exact .inl f
  by_cases b : S = B
  · subst S;exact .inl g
  have l := q.partner m ⟨j,t⟩ v w
  have k := q.swap.partner m ⟨j,t⟩ a b
  right
  have aux {L : Finset α} (e : Core R G S = Core R G L)
      (z : Disjoint (marks R G L) (marks R G S)) : Disjoint (marks R G L) S := by
    apply disjoint_left.mpr
    intro x r s
    by_cases o : x ∈ marks R G S
    · exact (disjoint_left.mp z r o).elim
    have u : x ∈ Core R G L := e ▸ mem_sdiff.mpr ⟨s,o⟩
    exact ((mem_sdiff.mp u).2 r).elim
  constructor
  · rcases l.1 with h|h
    · exact aux h l.2.symm
    have d := l.2
    rw [q.first.common m.toTops] at d ⊢
    exact aux h d.symm
  rcases k.1 with h|h
  · exact aux h k.2.symm
  have d := k.2
  rw [q.second.common m.toTops] at d ⊢
  exact aux h d.symm

end Sauer.Rigidity
