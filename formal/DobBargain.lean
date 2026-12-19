import DobSpill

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

/-- A safe purchase saving one unit can be combined with any
    book outside its range to save three units. -/
theorem Spine.bargain (p : Spine R G V d e f) (m : Data R G) (r : Rich R G)
    (a : Z ⊆ R) (n : V ∉ Z) (c : Uniform 3 C) (h : ∀ U ∈ Z, Local R G U C)
    (k : C.card + 1 ≤ 3 * Z.card) : Saves R G 3 := by
  let D := insert V Z
  let S := R \ D
  have g : D ⊆ R := insert_subset p.row a
  have s : S ⊆ R := sdiff_subset
  have affordable := fun U (j : U ∈ S) => m.affordable (s j) (r _ (s j))
  unfold Affordable at affordable
  choose! parts u l b using affordable
  let B := insert (V.erase d) C
  let X := B ∪ S.biUnion parts
  have hb : Uniform 3 B := by
    intro T i
    rcases mem_insert.mp i with rfl|e
    · exact m.short p.row p.left.old
    exact c _ e
  have x : Uniform 3 X := fun T i =>
    (mem_union.mp i).elim (hb T) (bundle_uniform u T)
  have last : ∀ U ∈ R, Lenient R G U X (fun _ => U ∈ ({V} : Family α) ∧ True) := by
    intro U i
    by_cases v : U = V
    · subst U
      have q := (book_single m p.row p.left p.right p.diff).enlarge
        (show ({V.erase d} : Family α) ⊆ X from
          singleton_subset_iff.mpr (mem_union_left _ (mem_insert_self _ _)))
      simpa only [mem_singleton,and_true] using q
    suffices w : Local R G U X from ⟨w.1,fun T t a b d => .inl (w.2 T t a b d)⟩
    by_cases y : U ∈ Z
    · exact (h _ y).enlarge ((subset_insert _ _).trans subset_union_left)
    have j : U ∈ S := mem_sdiff.mpr ⟨i,fun k => (mem_insert.mp k).elim v y⟩
    exact (l _ j).enlarge ((bundle_sub parts j).trans subset_union_right)
  have ok : GoodDiscount R G {V} (fun _ _ => True) := by
    intro T h a V v _ _
    exact ⟨live_card m.maximum m.uniform h a,fun _ w _ _ =>
      (mem_singleton.mp v).trans (mem_singleton.mp w).symm⟩
  refine ⟨X,x,use_discount m.maximum m.uniform ok last,?_⟩
  have q := sum_le_sum b
  rw [sum_const,smul_eq_mul] at q
  have j := card_biUnion_le.trans q
  have i : S.card = R.card - (Z.card + 1) := by
    rw [show S = R \ D from rfl,card_sdiff_of_subset g,show D = insert V Z from rfl,
      card_insert_of_notMem n]
  have z : Z.card + 1 ≤ R.card := by
    rw [← card_insert_of_notMem n]
    exact card_le_card g
  have y := card_union_le B (S.biUnion parts)
  have t := card_insert_le (V.erase d) C
  change X.card ≤ B.card + _ at y
  change B.card ≤ C.card + 1 at t
  omega

def Economy (R G : Family α) (U : Finset α) :=
  ∃ C, Uniform 3 C ∧ Local R G U C ∧ C.card ≤ 2

theorem Spine.costly (p : Spine R G V d e f) (m : Data R G) (r : Rich R G)
    (z : ¬Saves R G 3) (i : U ∈ R) (n : U ≠ V) : ¬Economy R G U := by
  rintro ⟨C,c,h,k⟩
  exact z (p.bargain m r (singleton_subset_iff.mpr i)
    (fun e => n (mem_singleton.mp e).symm) c (fun _ j => (mem_singleton.mp j).symm ▸ h)
    (by rw [card_singleton];omega))

end Sauer.Rigidity
