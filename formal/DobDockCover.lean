import DobDockStop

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

theorem Couple.paid (p : Couple R G tip V W d g b c e f)
    (j : Receipts R G {V,W} tip C) : Covers G C := by
  intro T t
  by_contra v
  obtain ⟨S,u,k⟩ := j.tail p.all t v
  have y : Lost R G {V,W} tip C T := ⟨j,t,v⟩
  have z {A} (i : A ∈ contacts R T) (n : A ∉ ({V,W} : Family α)) (a : ¬Two R G T A) :
      tip A ∉ S :=
    (y.exposed i n a).2.2 _ (in_contact.mpr ⟨p.shelf.rows u,k⟩)
  refine y.spill ?_
  intro A i n B j m a l
  by_contra r
  have x := z i n a
  have w := z j m l
  have q := p.less (mem_sdiff.mpr ⟨(in_contact.mp i).1,n⟩) (mem_sdiff.mpr ⟨(in_contact.mp j).1,m⟩)
    (y.exposed i n a).1 (y.exposed j m l).1 r
  have a0 : tip A ∈ proposal R G tip A := mem_insert_self _ _
  have b0 : tip B ∈ proposal R G tip B := mem_insert_self _ _
  rcases mem_insert.mp u with h|h
  · subst S
    rcases q with ⟨q,_⟩|⟨q,_⟩
    · exact x (mem_of_mem_erase (q ▸ a0 : tip A ∈ V.erase g))
    exact w (mem_of_mem_erase (q ▸ b0 : tip B ∈ V.erase g))
  obtain rfl := mem_singleton.mp h
  rcases q with ⟨_,q⟩|⟨_,q⟩
  · exact w (mem_of_mem_erase (q ▸ b0 : tip B ∈ S.erase g))
  exact x (mem_of_mem_erase (q ▸ a0 : tip A ∈ S.erase g))

structure Shortfall (M F : Family α) (U : Finset α) (R G : Family α)
    (tip : Finset α → α) (V W : Finset α) (d g b c e f : α) : Prop
    extends Couple R G tip V W d g b c e f where
  rem : Residue M F U R G
  short : ¬Saves M F 2

theorem Shortfall.flip (p : Shortfall M F U R G tip V W d g b c e f) :
    Shortfall M F U R G tip W V d g e f b c :=
  ⟨p.toCouple.flip,p.rem,p.short⟩

theorem Shortfall.late (p : Shortfall M F U R G tip V W d g b c e f)
    (i : a ∈ U) (n : a ∉ marks M F U) :
    ∃ T ∈ F, ∃ x, Arrear R {V,W} U a (catalog V W d b c) T x := by
  obtain ⟨Y,v,k⟩ := p.bill.toBooking.quota U a
  obtain ⟨T,t,x,u⟩ := k.overdue p.rem p.short i n (p.toCouple.paid k.toReceipts)
  exact ⟨T,t,x,u.owner,u.hit,u.books,fun y => u.unpaid (y.mono v)⟩

theorem Shortfall.meetV (p : Shortfall M F U R G tip V W d g b c e f) :
    (U ∩ V).card = 2 := by
  obtain ⟨a,i,n,l⟩ := p.rem.shelter W
  obtain ⟨T,t,x,u⟩ := p.late i n
  obtain ⟨S,j,y⟩ := u.hit
  have h := p.rem.joint j t y u.owner
  have v := u.books S j y
  simp only [mem_insert,mem_singleton] at v
  rcases v with rfl|rfl
  · exact h.size
  exact (h.away (l h.size)).elim

theorem Shortfall.fixed (p : Shortfall M F U R G tip V W d g b c e f) (i : a ∈ U)
    (l : a ∈ V) (r : a ∈ W) : a ∈ marks M F U := by
  by_contra u
  obtain ⟨T,t,x,k⟩ := p.late i u
  obtain ⟨S,j,h⟩ := k.hit
  have y := (p.rem.joint j t h k.owner).away
  have v := k.books S j h
  simp only [mem_insert,mem_singleton] at v
  exact v.elim (fun h => y (h.symm ▸ l)) (fun h => y (h.symm ▸ r))

end Sauer.Rigidity
