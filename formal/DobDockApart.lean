import DobDockChoose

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

theorem Shortfall.kill (p : Shortfall M F U R G tip V W d g b c e f)
    (j : a ∈ W) (u : a ∈ U) (n : a ∉ marks M F U) (r : Private M F U P)
    (o : Owner U P d w) (l : w ∉ V.erase g) : False := by
  obtain ⟨T,x,y,k⟩ := p.choose j u n
  obtain ⟨s,h,q⟩ := p.fresh
  have t := p.rem.raise_leaf p.left.row q.pr
  have i := p.left.left.old
  have z : a ≠ d := fun v => n (v.symm ▸ p.pinned)
  refine p.rem.toData.clash r t k.mem k.clear ?_ ?_ ?_
  · intro y
    have v : a ∈ P := o.mem.mpr (.inr ⟨z,u⟩)
    have b : w ∉ T := fun s =>
      (k.first.mem.mp s).elim (fun e => l (e.symm ▸ k.new)) (fun e => o.new e.2)
    exact o.new (y.unique o.fresh b v k.first.not_hole ▸ u)
  · have nt : s ∉ T := fun i =>
      (k.first.mem.mp i).elim (fun w => q.add (w.symm ▸ mem_of_mem_erase k.new)) (fun e => h e.2)
    refine apart_small (p.rem.toData.uniform _ t.mem) (S := (V.erase d).erase g) ?_ ?_
    · rw [card_erase_of_mem (mem_erase.mpr ⟨p.dg.symm,k.second.hole⟩),
        p.rem.toData.short (p.rem.mem.mp p.left.row).1 i]
    intro a v
    obtain ⟨b,t⟩ := mem_inter.mp v
    exact mem_erase.mpr ⟨fun y => k.second.not_hole (y ▸ t),
      (mem_insert.mp b).resolve_left (fun u => nt (u ▸ t))⟩
  refine apart_small (p.rem.toData.uniform _ r.mem) (S := insert w ((U ∩ V).erase d)) ?_ ?_
  · have b := card_insert_le w ((U ∩ V).erase d)
    rw [card_erase_of_mem (mem_inter.mpr ⟨p.old,i⟩),p.meetV] at b
    exact b
  intro b v
  obtain ⟨l,r⟩ := mem_inter.mp v
  rcases o.mem.mp l with e|⟨k,y⟩
  · exact mem_insert.mpr (.inl e)
  have := (mem_insert.mp r).resolve_left (fun z => h (z ▸ y))
  exact mem_insert_of_mem (mem_erase.mpr ⟨k,mem_inter.mpr ⟨y,mem_of_mem_erase this⟩⟩)

theorem Shortfall.stuck (p : Shortfall M F U R G tip V W d g b c e f) : False := by
  obtain ⟨j,P,q,k⟩ := marked.mp p.pinned
  obtain ⟨b,z,t⟩ := p.rem.toData.outside p.rem.row q.mem q.out q.hit
  have r : b = d := q.hit.unique t.hole t.not_hole j k
  subst b
  by_cases a : z ∉ V.erase g
  · obtain ⟨x,i,_,n⟩ := p.other
    exact p.kill (mem_inter.mp i).2 (mem_inter.mp i).1 n q t a
  obtain ⟨x,i,_,n⟩ := p.flip.other
  apply p.flip.kill (mem_inter.mp i).2 (mem_inter.mp i).1 n q t
  intro w
  have u := not_not.mp a
  have f : z ∈ V ∩ W := mem_inter.mpr ⟨mem_of_mem_erase u,mem_of_mem_erase w⟩
  rw [p.core,mem_insert,mem_singleton] at f
  exact t.new ((f.resolve_right (mem_erase.mp u).1).symm ▸ p.old)

end Sauer.Rigidity
