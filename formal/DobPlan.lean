import DobBiprice

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Rigidity
open Sauer.Exchanges Sauer.Exchanges.Triples
variable {α : Type*} [DecidableEq α]
variable {F M J K C D G L N R X Y Z : Family α}
variable {U V W H S A B T P Q E I O D' Z' A' B' V' W' L' Y' : Finset α}
variable {a b d e f h i j x y z u v t w p q r s c o g a' b' d' y' : α}
variable {l k n : ℕ} {tip : Finset α → α}

theorem Mirror.common (p : Mirror R G V W d g b c e f) (m : Data R G)
    (t : T ∈ G) (v : Touch V T) (w : Touch W T) : Pays (catalog V W d b c) T := by
  by_contra n
  have r : T ∉ R := fun i =>
    n ((m.maximum.2.1 _ p.left.row _ i v) ▸ p.left_base.covers)
  obtain ⟨a,x,k⟩ := m.outside p.left.row t r v
  have l : a ∈ W := (p.showW _).mpr (.inr (.inl (p.omit k n)))
  have o {z} (q : z ∉ W) (u : z ∈ V.erase d) : z ∈ T :=
    k.mem.mpr (.inr ⟨fun y => q (y.symm ▸ l),(mem_erase.mp u).2⟩)
  exact p.right.diff (w.symm.unique (o p.right.left.add p.view.bu) p.right.left.add
    (o p.right.right.add p.view.cu) p.right.right.add)

theorem Mirror.no_third (p : Mirror R G V W d g b c e f) (m : Data R G)
    (r : Rich R G) (z : ¬Saves R G 3) (i : U ∈ R) (u : U ∉ ({V,W} : Family α)) :
    2 ≤ (marks R G U).card := by
  by_contra! h
  obtain ⟨t,x,y,l,k,n⟩ := leaves m.maximum m.uniform i (by omega) (r _ i)
  have a : Spine R G U t x y := ⟨i,l,k,n⟩
  have e : ({V,W} : Family α) ⊆ R :=
    insert_subset p.left.row (singleton_subset_iff.mpr p.right.row)
  refine z (a.bargain m r e u (p.uniform m) ?_ ?_)
  · intro P j
    rcases mem_insert.mp j with rfl|b
    · exact p.localV m
    rw [mem_singleton.mp b]
    exact p.localW m
  rw [card_pair p.different]
  have := catalog_le (V := V) (W := W) (d := d) (b := b) (c := c)
  omega

structure Pressed (R G : Family α) : Prop extends Data R G where
  rich : Rich R G
  tight : ¬Saves R G 3

theorem Data.shelves (m : Data R G) (s : D ⊆ R)
    (h : ∀ U ∈ R \ D, 2 ≤ (marks R G U).card) (i : V ∈ R) :
    ∃ tip, Shelves R G D tip := by
  obtain ⟨x,_⟩ := m.pos i
  let : Inhabited α := ⟨x⟩
  choose! tip z using fun U (j : U ∈ R \ D) =>
    top_exists m.maximum m.uniform (mem_sdiff.mp j).1 (h _ j)
  exact ⟨tip,m,s,fun U j => ⟨m,(mem_sdiff.mp j).1,h _ j,z _ j⟩⟩

theorem Pressed.books (m : Pressed R G) (p : Spine R G V d e f) :
    (∃ tip, Shelves R G {V} tip) ∨
    ∃ W g b c tip, Mirror R G V W d g b c e f ∧ Shelves R G {V,W} tip := by
  by_cases h : ∀ U ∈ R \ {V}, 2 ≤ (marks R G U).card
  · exact .inl (m.toData.shelves (singleton_subset_iff.mpr p.row) h p.row)
  push Not at h
  obtain ⟨U,j,l⟩ := h
  obtain ⟨i,v⟩ := mem_sdiff.mp j
  obtain ⟨t,x,y,a,k,n⟩ := leaves m.maximum m.uniform i (by omega) (m.rich _ i)
  have w : Spine R G U t x y := ⟨i,a,k,n⟩
  have h := w.costly m.toData m.rich m.tight p.row (fun q => v (mem_singleton.mpr q.symm))
  obtain ⟨W,g,b,c,q⟩ := p.mirror m.toData h
  obtain ⟨tip,o⟩ := m.toData.shelves
    (insert_subset p.row (singleton_subset_iff.mpr q.right.row))
    (fun _ z => q.no_third m.toData m.rich m.tight (mem_sdiff.mp z).1 (mem_sdiff.mp z).2) p.row
  exact .inr ⟨W,g,b,c,tip,q,o⟩

end Sauer.Rigidity
