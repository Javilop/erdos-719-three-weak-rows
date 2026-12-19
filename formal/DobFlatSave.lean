import DobFlatPlan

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

/-- The six labels assigned to V,W can be shared. One of them is
the common triple consisting of E and the tip. -/
theorem Flat.save (p : Flat R G tip U V W E A B h) (g : Residue M F U R G)
    (s : Selected M F U d)
    (c : Uniform 3 X) (k : X.card ≤ 5) (v : Pays X V) (w : Pays X W)
    (f : ∀ a ∈ A, ∀ b ∈ B, Corner G (others R V W) E a b → Pays X (insert a (insert b E)))
    (r : RowBill F (others R V W) U E A B d X)
    (l : RowBill F (others R V W) U E B A d X) : Saves M F 2 := by
  obtain ⟨C,j⟩ := p.toTops.defaults U (show others R V W ⊆ R from sdiff_subset)
  let Y := insert (insert h E) X ∪ C
  have t : X ⊆ Y := (subset_insert _ _).trans subset_union_left
  have conditions : ∀ L ∈ others R V W, defaultBill U L ⊆ Y :=
    fun L i => (j.demands _ i).trans subset_union_right
  have inside : Inside (others R V W) G tip Y :=
    fun L i T m u => (j.inside L i T m u).mono subset_union_right
  have pay : Covers G Y := p.pay_inside g (mem_union_left _ (mem_insert_self _ _))
    (v.mono t) (w.mono t) conditions inside (fun _ i _ j n => (f _ i _ j n).mono t)
  refine g.invoice s ?_ ?_ pay ?_
  · intro Z hZ
    rcases mem_union.mp hZ with z|i
    · rcases mem_insert.mp z with rfl|u
      · rw [← p.stem];exact p.toTops.stem_card p.left p.prime
      exact c _ u
    exact j.unif _ i
  · have := card_union_le (insert (insert h E) X) C
    have := card_insert_le (insert h E) X
    have := j.bound
    rw [p.count]
    unfold Y
    omega
  rintro T t₀ i x o e ⟨L,u,m⟩
  have q : ∀ S ∈ others R V W, Touch S T → Pays Y T :=
    fun _ a b => (g.joint (other.mp a).1 t₀ b o).paid (conditions _ a) True.intro
  by_contra n
  have z : Isolated (others R V W) T := ⟨fun _ a b => n (q _ a b)⟩
  by_cases a : L = V
  · subst L;exact n ((p.pay_requests r t₀ e o z (g.joint p.left t₀ m o)).mono t)
  by_cases a' : L = W
  · subst L;rw [others_comm] at z l
    exact n ((p.flip.pay_requests l t₀ e o z (g.joint p.right t₀ m o)).mono t)
  exact n (q _ (other.mpr ⟨u,a,a'⟩) m)

theorem Flat.ordinary (p : Flat R G tip U V W E A B h)
    (n : S ⊆ E) : Uniform 3 (strips A S) ∧ (strips A S).card ≤ S.card := by
  refine ⟨?_,card_image_le⟩
  intro L j
  obtain ⟨x,i,rfl⟩ := mem_strips.mp j
  rw [card_insert_of_notMem (disjoint_left.mp p.ea (n i)),p.asize]

theorem Flat.some (p : Flat R G tip U V W E A B h)
    (n : S ⊆ E) (k : S.Nonempty) : Pays (strips A S) V := by
  obtain ⟨x,i⟩ := k
  exact ⟨_,mem_image_of_mem _ i,insert_subset (p.head (n i)) p.tail⟩

end Sauer.Rigidity
