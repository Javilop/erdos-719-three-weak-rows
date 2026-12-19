import DobPages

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

theorem Ordinary.shield (p : Ordinary R G tip U) (t : T ∈ G) (r : T ∉ R)
    (a : ListedBase R G V C) (b : Touch U T) (c : Touch V T)
    (j : V ∈ R) (n : ¬Pays C T) (v : ¬Two R G T V)
    (l : Private R G U P) (o : ¬Touch P T) (w : Private R G V Q) (y : ¬Touch Q T)
    (h : tip U ∉ V) (ne : U ≠ V) : ¬Touch P Q := by
  intro z
  obtain ⟨d,x,e,f,A,i,m,k,s⟩ := a.turn p.toData t r c n v w y
  obtain ⟨u,v,q⟩ := p.toData.outside p.row t r b
  obtain ⟨b,g⟩ := p.bending t (back q) l o
  have be : v ≠ e := by
    rintro rfl
    exact ne (p.maximum.2.1 _ p.row _ j ((back q).hole_inj i))
  have bx : u ≠ x := by
    rintro rfl
    exact ne (p.maximum.2.1 _ p.row _ j ((back q).new_inj i))
  rcases g.clash s (back q) i be bx
      (fun z => ne (l.only _ j z).symm) (fun z => ne (w.only _ p.row z)) z with
    ⟨_,_,u⟩|⟨u,_⟩
  · subst d
    exact ne (m.only _ p.row ((back q).hole_inj k))
  exact h (u.symm ▸ i.fresh)

theorem Ordinary.union_tip (p : Ordinary R G tip U) (q : Ordinary R G tip V)
    (t : T ∈ G) (r : T ∉ R) (b : Touch U T) (c : Touch V T)
    (l : Private R G U P) (o : ¬Touch P T) (w : Private R G V Q) (y : ¬Touch Q T)
    (h : tip U ∉ V) (ne : U ≠ V) (z : Touch P Q) : tip U = tip V := by
  obtain ⟨u,v,m⟩ := p.toData.outside p.row t r b
  obtain ⟨x,e,i⟩ := p.toData.outside q.row t r c
  obtain ⟨a,g⟩ := p.bending t (back m) l o
  obtain ⟨d,s⟩ := q.bending t (back i) w y
  have be : v ≠ e := by
    rintro rfl
    exact ne (p.maximum.2.1 _ p.row _ q.row ((back m).hole_inj (back i)))
  have bx : u ≠ x := by
    rintro rfl
    exact ne (p.maximum.2.1 _ p.row _ q.row ((back m).new_inj (back i)))
  rcases g.clash s (back m) (back i) be bx
      (fun z => ne (l.only _ q.row z).symm) (fun z => ne (w.only _ p.row z)) z with
    ⟨e,_⟩|⟨e,_⟩
  · exact e
  exact (h (e.symm ▸ i.hole)).elim

end Sauer.Rigidity
