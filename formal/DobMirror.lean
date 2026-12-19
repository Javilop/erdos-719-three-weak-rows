import DobMarry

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

structure Mirror (R G : Family α) (V W : Finset α) (d g b c e f : α) : Prop where
  left : Spine R G V d e f
  right : Spine R G W d b c
  view : Help R G V W d b c e f
  core : V ∩ W = {d,g}
  dg : d ≠ g

theorem Spine.mirror (p : Spine R G V d e f) (m : Data R G) (v : ¬Economy R G V) :
    ∃ W g b c, Mirror R G V W d g b c e f := by
  obtain ⟨W,j,b,c,h⟩ := p.marry m v
  have t := card_sdiff_add_card_inter V W
  rw [h.cut,m.size p.row,card_pair h.bc] at t
  have i : d ∈ V ∩ W := mem_inter.mpr ⟨p.left.old,h.first.old⟩
  obtain ⟨g,k,n,r⟩ := twin (by omega : (V ∩ W).card = 2) i
  have x : V ∩ W = {d,g} := by
    refine eq_of_subset_of_card_le ?_ (by rw [card_pair n.symm];omega)
    intro u l
    exact mem_insert.mpr (or_iff_not_imp_right.mpr fun w => r _ l (fun s => w (mem_singleton.mpr s)))
  exact ⟨W,g,b,c,p,⟨j,h.first,h.second,h.bc⟩,h,x,n.symm⟩

theorem Mirror.flip (p : Mirror R G V W d g b c e f) :
    Mirror R G W V d g e f b c := by
  have v := p.view
  have eW : e ∈ W := (v.sq _).mpr (.inl rfl)
  have fW : f ∈ W := (v.sq _).mpr (.inr (.inl rfl))
  have ee : e ∈ W.erase d := mem_erase.mpr
    ⟨fun z => p.left.left.add (z.symm ▸ p.left.left.old),eW⟩
  have ff : f ∈ W.erase d := mem_erase.mpr
    ⟨fun z => p.left.right.add (z.symm ▸ p.left.right.old),fW⟩
  refine ⟨p.right,p.left,⟨v.first,v.second,v.bc,ee,ff,v.ef,?_,v.left,v.right⟩,
    by rw [inter_comm,p.core],p.dg⟩
  intro i
  rw [v.sq]
  have := v.left.add
  have := v.right.add
  have := (mem_erase.mp v.bu).2
  have := (mem_erase.mp v.cu).2
  grind

theorem Mirror.different (p : Mirror R G V W d g b c e f) : V ≠ W :=
  fun i => p.right.left.add (i ▸ (mem_erase.mp p.view.bu).2)

theorem Mirror.showV (p : Mirror R G V W d g b c e f) (i : α) :
    i ∈ V ↔ i = d ∨ i = g ∨ i = b ∨ i = c := by
  have h : V = (V ∩ W) ∪ (V \ W) := by
    ext x; simp only [mem_union,mem_inter,mem_sdiff];grind
  conv_lhs => rw [h,p.core,p.view.cut]
  simp only [mem_union,mem_insert,mem_singleton]
  grind

theorem Mirror.showW (p : Mirror R G V W d g b c e f) (i : α) :
    i ∈ W ↔ i = d ∨ i = g ∨ i = e ∨ i = f := p.flip.showV i

theorem Mirror.guard (p : Mirror R G V W d g b c e f) (m : Data R G)
    (j : a ∈ V.erase d) (v : a ∈ W) : ¬ Offender R G V d a e f := by
  rintro ⟨X,i,x,k,_,s,u⟩
  have q := p.view
  have y := m.share p.right.row i (three_tips p.left.left p.left.right p.left.diff)
    (square_tips p.left.left q.sq q.bu q.cu) (square_tips p.left.left s j k)
  exact u.add (y ▸ v)

end Sauer.Rigidity
