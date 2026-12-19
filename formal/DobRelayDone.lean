import DobRelayTips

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

theorem Rect.inter (p : Rect R G tip V W E A B h) : V ∩ W = E := by
  apply Subset.antisymm _ (subset_inter p.head p.flip.head)
  rw [p.vx,p.wx]
  intro i j
  obtain ⟨l,r⟩ := mem_inter.mp j
  by_contra f
  exact disjoint_left.mp p.ab ((mem_union.mp l).resolve_left f) ((mem_union.mp r).resolve_left f)

/-- A single point of the common pair in the weak row. -/
theorem Rect.one (p : Rect R G tip V W E A B h) (g : Residue M F U R G)
    (q : (U ∩ V).card = 2) (t : (U ∩ W).card = 2) (e : U ∩ E = {a}) :
    Saves M F 2 := by
  by_contra y
  obtain ⟨i,s⟩ := g.selected
  obtain ⟨d,b,l⟩ := p.slice q e
  obtain ⟨f,c,r⟩ := p.flip.slice t e
  obtain ⟨V',j,n,v⟩ := l.target p g y
  obtain ⟨W',k,o,w⟩ := r.target p.flip g y
  have x := mem_inter.mp l.first
  have u : a ∉ U ∩ V' := fun t => disjoint_left.mp (p.clean j n) x.2 (mem_inter.mp t).2
  have z : a ∉ U ∩ W' := fun t => disjoint_left.mp (p.flip.clean k o) x.2 (mem_inter.mp t).2
  have h₀ := l.fresh p g
  obtain ⟨⟨b₀,j₀⟩,ew⟩ := four_pairs (g.toData.size g.row) x.1 inter_subset_left
    inter_subset_left v w (p.different_pair j n v k o h₀) u z
  have he := p.separate j n o
  have jh := l.pair_eq p g s y j n v
  have kh := r.pair_eq p.flip g s y k o w
  have wh : h ∈ W' \ U := mem_sdiff.mpr ⟨p.flip.request o (mem_insert_self _ _),h₀⟩
  have vh : h ∈ V' \ U := mem_sdiff.mpr ⟨p.request n (mem_insert_self _ _),h₀⟩
  obtain ⟨bv,bw⟩ := mem_inter.mp j₀
  have eq : i ∈ U ∩ V' ↔ i ∈ U ∩ W' := by
    constructor
    · intro a'
      by_contra c'
      exact y (r.inbound p.flip g s k o w wh j he (swap_of_inter v a' c' vh bw bv))
    intro a'
    by_contra c'
    exact y (l.inbound p g s j n v vh k he.symm (swap_of_inter w a' c' wh bv bw))
  have no : i ∉ U ∩ V' := by
    intro h'
    have g' : i ∈ V ∩ W :=
      mem_inter.mpr ⟨(mem_inter.mp (jh.mpr h')).2,(mem_inter.mp (kh.mpr (eq.mp h'))).2⟩
    rw [p.inter] at g'
    exact disjoint_left.mp (p.clean j n) g' (mem_inter.mp h').2
  have ne : i ≠ a := by
    rintro rfl
    exact no (jh.mp (mem_inter.mpr ⟨x.1,p.head x.2⟩))
  exact no ((mem_union.mp (show i ∈ (U ∩ V') ∪ (U ∩ W') from
    ew.symm ▸ mem_erase.mpr ⟨ne,s.1⟩)).elim id eq.mpr)

end Sauer.Rigidity
