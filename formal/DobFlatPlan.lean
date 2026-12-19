import DobFlatOwners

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

def Corner (G D : Family α) (E : Finset α) (a b : α) : Prop :=
  insert a (insert b E) ∈ G ∧ Isolated D (insert a (insert b E))

def Ask (F D : Family α) (U : Finset α) (i x : α) : Prop :=
  ∃ T ∈ F, Owner U T i x ∧ Isolated D T

def RowBill (F D : Family α) (U E A B : Finset α) (d : α) (X : Family α) : Prop :=
  ∀ i ∈ B, i ≠ d → ∀ x ∈ E, Ask F D U i x → insert x A ∈ X

theorem Flat.stem (p : Flat R G tip U V W E A B h) :
    Rigidity.stem R G tip V = insert h E := by
  rw [Rigidity.stem,p.va,p.vh,p.vx]
  congr 1
  ext i
  simp only [mem_sdiff,mem_union]
  have z : i ∈ E → i ∉ A := fun j => disjoint_left.mp p.ea j
  grind

theorem Flat.pay_top (p : Flat R G tip U V W E A B h)
    (g : Residue M F U R G) (s : insert h E ∈ C) (v : Pays C V)
    (c : ∀ L ∈ others R V W, defaultBill U L ⊆ C) (t : T ∈ G)
    (j : T ⊆ insert (tip V) V) : Pays C T := by
  rcases p.toTops.in_top p.left t j with rfl|⟨d,o⟩
  · exact v
  by_cases k : d ∈ marks R G V
  · rw [← p.stem] at s
    exact ⟨_,s,stem_good o k⟩
  exact p.extra_paid g ⟨t,d,k,o⟩ c

theorem Flat.pay_requests (p : Flat R G tip U V W E A B h)
    (f : RowBill F (others R V W) U E A B d C) (t : T ∈ F) (e : i ≠ d)
    (o : Owner U T i x) (q : Isolated (others R V W) T)
    (j : JointOwner U V T i x) : Pays C T := by
  have v := o.hole
  rw [p.ux,mem_union] at v
  have r := v.resolve_left (fun k => j.away (p.tail k))
  have b : x ∈ E := p.diff ▸ j.new
  have y := j.face
  rw [p.face] at y
  exact ⟨_,f _ r e _ b ⟨T,t,o,q⟩,y⟩

theorem Flat.pay_inside (p : Flat R G tip U V W E A B h)
    (g : Residue M F U R G) (s : insert h E ∈ C) (v : Pays C V) (w : Pays C W)
    (c : ∀ L ∈ others R V W, defaultBill U L ⊆ C)
    (z : Inside (others R V W) G tip C)
    (f : ∀ a ∈ A, ∀ b ∈ B, Corner G (others R V W) E a b → Pays C (insert a (insert b E))) :
    Covers G C := by
  intro T t
  rcases p.ext _ t with ⟨L,j,r⟩|⟨a,u,b,k,rfl⟩
  · by_cases e : L = V
    · subst L;exact p.pay_top g s v c t r
    by_cases q : L = W
    · subst L;exact p.flip.pay_top g s w (by rw [others_comm];exact c) t r
    exact z _ (other.mpr ⟨j,e,q⟩) _ t r
  by_cases h : Isolated (others R V W) (insert a (insert b E))
  · exact f a u b k ⟨t,h⟩
  by_contra n
  exact h ⟨fun _ i j => n (p.corner_paid g u k rfl i j (c _ i))⟩

end Sauer.Rigidity
