import DobPlanDelivery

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

theorem Fixed.solo_cover (p : Fixed R G {V} tip C)
    (w : Receipts R G {V} tip X) : Covers G X := by
  intro T t
  by_contra v
  have y : Lost R G {V} tip X T := ⟨w,t,v⟩
  obtain ⟨A,i,l⟩ := w.tail p.solo_all t v
  obtain rfl := mem_singleton.mp i
  have j := p.rows (mem_singleton_self A)
  refine y.spill ?_
  intro U r g _ _ _ a _
  have x := y.exposed r g a
  have f := p.in_one U (mem_sdiff.mpr ⟨(in_contact.mp r).1,g⟩) x.1
  exact (x.2.2 _ (in_contact.mpr ⟨j,l⟩) (f (mem_insert_self _ _))).elim

theorem Fixed.solo_done (p : Fixed R G {V} tip C)
    (a : Residue M F U R G) : Saves M F 2 := by
  by_contra n
  obtain ⟨d,k,b,e⟩ := a.shelter V
  obtain ⟨Y,_,l⟩ := p.toBooking.quota U d
  obtain ⟨T,t,x,u⟩ := l.overdue a n k b (p.solo_cover l.toReceipts)
  obtain ⟨W,j,y⟩ := u.hit
  have z := mem_singleton.mp (u.books W j y)
  subst W
  have h := a.joint j t y u.owner
  exact h.away (e h.size)

end Sauer.Rigidity
