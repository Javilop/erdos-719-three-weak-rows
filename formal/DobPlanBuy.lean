import DobRelayOrd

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

structure Booking (R G D : Family α) (tip : Finset α → α) (C : Family α) :
    Prop extends Shelves R G D tip where
  bases : ∀ U ∈ D, ListedBase R G U C
  common : ∀ U ∈ D, ∀ V ∈ D, U ≠ V → ∀ T ∈ G, Touch U T → Touch V T → Pays C T
  uniformC : Uniform 3 C
  price : C.card + 2 ≤ 3 * D.card

theorem Shelves.solo (t : Shelves R G {V} tip) (p : Spine R G V d e f) :
    Booking R G {V} tip {V.erase d} := by
  refine ⟨t,?_,?_,?_,by rw [card_singleton,card_singleton]⟩
  · intro U u
    rw [mem_singleton.mp u]
    exact ⟨_,_,_,p,mem_singleton_self _⟩
  · intro U u W w n
    exact (n ((mem_singleton.mp u).trans (mem_singleton.mp w).symm)).elim
  intro T i
  rw [mem_singleton.mp i]
  exact t.toData.short p.row p.left.old

theorem Shelves.paired (t : Shelves R G {V,W} tip) (p : Mirror R G V W d g b c e f) :
    Booking R G {V,W} tip (catalog V W d b c) := by
  refine ⟨t,?_,?_,p.uniform t.toData,?_⟩
  · intro U u
    simp only [mem_insert,mem_singleton] at u
    rcases u with rfl|rfl
    · exact p.left_base
    exact p.right_base
  · intro U u P k h T j x y
    simp only [mem_insert,mem_singleton] at u k
    rcases u with rfl|rfl <;> rcases k with rfl|rfl
    · exact (h rfl).elim
    · exact p.common t.toData j x y
    · exact p.common t.toData j y x
    exact (h rfl).elim
  rw [card_pair p.different]
  exact Nat.add_le_add_right catalog_le 2

theorem Booking.increase (p : Booking R G D tip C) (a : C ⊆ Y)
    (l : ∀ U ∈ R \ D, Honest G tip U Y) : Receipts R G D tip Y := by
  refine ⟨p.toShelves,?_,l,?_⟩
  · intro U i
    obtain ⟨d,e,f,q,j⟩ := p.bases _ i
    exact ⟨d,e,f,q,a j⟩
  exact fun _ i _ j n _ t u v => (p.common _ i _ j n _ t u v).mono a

theorem Receipts.at_most_one (p : Receipts R G D tip C)
    (v : ∀ U ∈ R \ D, U ≠ V → Dual R G U → Spent R G U C) : Covers G C := by
  intro T t
  by_contra x
  have a : Lost R G D tip C T := ⟨p,t,x⟩
  have k {U} (i : U ∈ contacts R T) (n : U ∉ D) (s : ¬Two R G T U) : U = V := by
    obtain ⟨b,w,_⟩ := a.exposed i n s
    exact Classical.byContradiction fun g => w (v _ (mem_sdiff.mpr ⟨(in_contact.mp i).1,n⟩) g b)
  exact a.spill fun _ i n _ j w r f => (k i n r).trans (k j w f).symm

end Sauer.Rigidity
