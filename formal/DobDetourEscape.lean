import DobDetour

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

structure LightBill (R G : Family α) (tip : Finset α → α) (V W A B : Finset α)
    (d : α) (X C : Family α) : Prop where
  unif : Uniform 3 C
  bound : C.card + 3 ≤ 3 * R.card
  inside : Inside R G tip C
  kept : B.erase d ∈ C
  receipts : ∀ S ∈ R, ¬Dual R G S → clauses X tip S ⊆ C
  spent : ∀ S ∈ R, Dual R G S → ¬Spent R G S C →
    (requests R G tip {V,W,A} S).Nonempty

theorem Aside.make (q : Aside R G tip V W A B) (m : Tops R G tip)
    (d : i ∈ marks R G B) (x : Uniform 3 X) (k : X.card ≤ 2) :
    ∃ C, LightBill R G tip V W A B i X C := by
  choose! parts c using fun S (j : S ∈ R) => q.supply m d x k j
  have t := q.triad m
  have l := bundle_cost (fun S (j : S ∈ R) => (c S j).local_cost)
  rw [fee_total t.all.rows,t.count] at l
  have u := q.link.target.row
  refine ⟨_,bundle_uniform (parts := parts) (fun _ j => (c _ j).local_rule.uniform),l,?_,
    bundle_sub parts u ((c B u).keeps rfl),
    fun _ j y => ((c _ j).other y).trans (bundle_sub parts j),?_⟩
  · intro S j T t v
    by_cases f : S ∈ ({V,W,A} : Family α)
    · rcases (c S j).local_rule.pays _ t v with p|e
      · exact p.mono (bundle_sub parts j)
      exact m.delivery j f (fun L l => (c L l).local_rule) e
    exact ((c S j).outside f T t v).mono (bundle_sub parts j)
  intro S j b n
  exact nonempty_iff_ne_empty.mpr fun w =>
    n (fun _ i => bundle_sub parts j ((c _ j).local_rule.keeps w b _ i))

theorem Aside.heads (q : Aside R G tip V W A B) (m : Tops R G tip)
    (k : LightBill R G tip V W A B d X C) (h : Hidden R G tip T) (n : ¬Pays C T)
    (j : S ∈ classAt R G tip T (.some i)) (b : ¬Two R G T S) :
    S = V ∨ S = B ∨ S = W := by
  have u := (on_class.mp j).1
  have v := (in_contact.mp u).1
  obtain ⟨s,r⟩ := m.requires h.1 h.notin k.inside n u b
  obtain ⟨L,l⟩ := k.spent _ v s r
  rcases q.receive m v l with ⟨e,_⟩|⟨e,_⟩|⟨e,_⟩
  · exact .inr (.inr e)
  · exact .inl e
  exact .inr (.inl e)

theorem Aside.occur (q : Aside R G tip V W A B) (m : Tops R G tip)
    (k : LightBill R G tip V W A B d X C) (h : Hidden R G tip T) (n : ¬Pays C T) :
    V ∈ contacts R T ∧ B ∈ contacts R T ∧ ¬Two R G T V ∧ ¬Two R G T B := by
  obtain ⟨i,S,L,u,v,s,r,f,_⟩ := h.two m
  have x := q.heads m k h n u s
  have y := q.heads m k h n v r
  have e := (member_tip u).trans (member_tip v).symm
  have ne := q.loop.to.far m
  have := q.eq
  have c := (on_class.mp u).1
  have b := (on_class.mp v).1
  grind

structure Escape (R G : Family α) (tip : Finset α → α) (V B : Finset α)
    (d : α) (X : Family α) (T : Finset α) : Prop where
  hidden : Hidden R G tip T
  v : V ∈ contacts R T
  b : B ∈ contacts R T
  lossV : ¬Two R G T V
  lossB : ¬Two R G T B
  keep : d ∈ T
  avoid : ∀ S ∈ R, ¬Dual R G S → ∀ L ∈ X, L ⊆ S → ¬L ⊆ T

theorem Aside.escape (q : Aside R G tip V W A B) (m : Scarce R G tip)
    (d : i ∈ marks R G B) (x : Uniform 3 X) (k : X.card ≤ 2) :
    ∃ T, Escape R G tip V B i X T := by
  obtain ⟨C,c⟩ := q.make m.toTops d x k
  obtain ⟨T,t,v⟩ : ∃ T ∈ G, ¬Pays C T := by
    by_contra! h
    exact m.stop ⟨C,c.unif,h,c.bound⟩
  have h : Hidden R G tip T := ⟨t,fun _ j l => v (c.inside _ j _ t l)⟩
  obtain ⟨u,b,r,l⟩ := q.occur m.toTops c h v
  refine ⟨T,h,u,b,r,l,?_,?_⟩
  · by_contra e
    exact v ⟨_,c.kept,(in_contact.mp b).2.side (mark_sub d) e⟩
  intro S j y L w a z
  exact v ⟨L,c.receipts _ j y (mem_clauses.mpr ⟨w,a.trans (subset_insert _ _)⟩),z⟩

end Sauer.Rigidity
