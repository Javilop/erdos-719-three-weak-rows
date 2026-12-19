import DobPack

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

theorem Flat.small (p : Flat R G tip U V W E A B h) (o : Owner V O a h)
    (u : a ∈ A) (f : Owner U P i x) (t : P.card = 4) : ¬Touch P O := by
  refine apart_small t (S := insert x (A.erase a)) ?_ ?_
  · have := card_insert_le x (A.erase a)
    rw [card_erase_of_mem u,p.asize] at this
    omega
  intro d q
  obtain ⟨j,l⟩ := mem_inter.mp q
  rcases f.mem.mp j with rfl|e
  · exact mem_insert_self _ _
  have g : d ∈ V := ((o.mem.mp l).resolve_left (fun k => p.outside (k ▸ e.2))).2
  exact mem_insert_of_mem (mem_erase.mpr ⟨fun h => o.not_hole (h ▸ l),p.face ▸ mem_inter.mpr ⟨e.2,g⟩⟩)

theorem Flat.corner_top (p : Flat R G tip U V W E A B h) (o : Owner V O a h)
    (u : b ∈ B) (k : T.card = 4) (q : T = insert a (insert b E)) : ¬Touch T O := by
  refine apart_small k p.es.le ?_
  intro d l
  obtain ⟨i,j⟩ := mem_inter.mp l
  rw [q,mem_insert,mem_insert] at i
  rcases i with rfl|rfl|m
  · exact (o.not_hole j).elim
  · rcases o.mem.mp j with rfl|e
    · exact (p.flip.out (p.flip.tail u)).elim
    have := e.2
    rw [p.vx,mem_union] at this
    exact this.resolve_right (fun k => disjoint_left.mp p.ab k u)
  exact m

theorem Flat.corner_ask (p : Flat R G tip U V W E A B h) (o : Owner U P a z)
    (k : T.card = 4) (q : T = insert a (insert b E)) : ¬Touch T P := by
  have g : ({b,z} : Finset α).card ≤ 2 :=
    (card_insert_le _ _).trans (by rw [card_singleton])
  refine apart_small k g ?_
  intro d l
  obtain ⟨i,j⟩ := mem_inter.mp l
  rw [q,mem_insert,mem_insert] at i
  rcases i with rfl|rfl|m
  · exact (o.not_hole j).elim
  · exact mem_insert_self _ _
  have t := (o.mem.mp j).resolve_right (fun h => disjoint_left.mp p.cold h.2 m)
  exact mem_insert_of_mem (mem_singleton.mpr t)

end Sauer.Rigidity
