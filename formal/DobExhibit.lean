import DobColumns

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

theorem Node.marked (p : Node R G V) (m : Tops R G tip) (i : d ∈ marks R G V)
    (j : f ∈ marks R G V) (n : f ≠ d) :
    Private R G V (insert (tip V) (insert f (Core R G V))) := by
  obtain ⟨U,u,o⟩ := (m.top _ p.row).get i
  have b : V.erase d = insert f (Core R G V) := by
    refine (eq_of_subset_of_card_le (insert_subset (mem_erase.mpr ⟨n,mark_sub j⟩) ?_) ?_).symm
    · intro a k
      obtain ⟨g,e⟩ := mem_sdiff.mp k
      exact mem_erase.mpr ⟨fun h => e (h.symm ▸ i),g⟩
    rw [card_erase_of_mem o.hole,m.toData.size p.row,
      card_insert_of_notMem (fun (r : f ∈ Core R G V) => (mem_sdiff.mp r).2 j),p.core m.toData]
  rwa [o.eq,b] at u

theorem Link.witness (p : Link R G tip V W) (m : Tops R G tip) :
    ∃ u ∈ Core R G V, Extra R G tip V (insert (tip V) (insert u (marks R G V))) := by
  obtain ⟨T,k⟩ := p.arrow.1
  obtain ⟨d,g,o⟩ := k.2
  obtain ⟨u,i,n,_⟩ := twin (p.source.core m.toData) (mem_sdiff.mpr ⟨o.hole,g⟩)
  obtain ⟨j,h⟩ := mem_sdiff.mp i
  have b : V.erase d = insert u (marks R G V) := by
    refine (eq_of_subset_of_card_le (insert_subset (mem_erase.mpr ⟨n,j⟩) ?_) ?_).symm
    · exact fun _ l => mem_erase.mpr ⟨fun w => g (w ▸ l),Sauer.mark_sub l⟩
    rw [card_erase_of_mem o.hole,m.toData.size p.source.row,
      card_insert_of_notMem h,show (marks R G V).card = 2 from p.source.dual]
  exact ⟨_,i,by rwa [o.eq,b] at k⟩

theorem Isolated.reduce (i : Isolated R T) (s : D ⊆ R) : Isolated D T :=
  ⟨fun _ j => i.free _ (s j)⟩

def Stands (D G : Family α) (T : Finset α) := T ∈ G ∧ Isolated D T

theorem FiveCols.exchange (p : FiveCols E I O Y' x y d f h z u)
    (m : Data R G) (a : D ⊆ R) (b : R.card ≤ D.card + 4)
    (t : Stands D G (insert x (insert d E)))
    (s : Stands D G (insert y (insert f I)))
    (o : Stands D G (insert h (insert f E)))
    (w : Stands D G (insert z (insert d I)))
    (l : Stands D G (insert h (insert u O))) : False := by
  have c := m.uniform _ t.1
  have e := m.uniform _ s.1
  have g := m.uniform _ o.1
  exact m.five a b t.1 s.1 o.1 w.1 l.1 t.2 s.2 o.2 w.2 l.2
    (p.apart01 c) (p.apart02 c) (p.apart03 c) (p.apart04 c)
    (p.apart12 e) (p.apart13 e) (p.apart14 e)
    (p.apart23 g) (p.apart24 g) (p.apart34 (m.uniform _ w.1))

end Sauer.Rigidity
