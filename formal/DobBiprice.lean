import DobMirror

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

def catalog (V W : Finset α) (d b c : α) : Family α :=
  {V.erase d,W.erase d,V.erase b,V.erase c}

theorem catalog_le : (catalog V W d b c).card ≤ 4 :=
  (card_insert_le _ _).trans
    (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ card_le_two)))

theorem Mirror.uniform (p : Mirror R G V W d g b c e f) (m : Data R G) :
    Uniform 3 (catalog V W d b c) := by
  intro T i
  simp only [catalog,mem_insert,mem_singleton] at i
  rcases i with rfl|rfl|rfl|rfl
  · exact m.short p.left.row p.left.left.old
  · exact m.short p.right.row p.right.left.old
  · exact m.short p.left.row (mem_erase.mp p.view.bu).2
  exact m.short p.left.row (mem_erase.mp p.view.cu).2

theorem Mirror.left_base (p : Mirror R G V W d g b c e f) :
    ListedBase R G V (catalog V W d b c) :=
  ⟨_,_,_,p.left,mem_insert_self _ _⟩

theorem Mirror.right_base (p : Mirror R G V W d g b c e f) :
    ListedBase R G W (catalog V W d b c) :=
  ⟨_,_,_,p.right,mem_insert_of_mem (mem_insert_self _ _)⟩

theorem Mirror.omit (p : Mirror R G V W d g b c e f) (o : Owner V T a x)
    (n : ¬Pays (catalog V W d b c) T) : a = g := by
  have v : V.erase a ∉ catalog V W d b c := fun j =>
    n ⟨_,j,by rw [o.eq];exact subset_insert _ _⟩
  rcases (p.showV _).mp o.hole with rfl|t|rfl|rfl
  · exact (v (mem_insert_self _ _)).elim
  · exact t
  · exact (v (by simp [catalog])).elim
  exact (v (by simp [catalog])).elim

theorem Mirror.localV (p : Mirror R G V W d g b c e f) (m : Data R G) :
    Local R G V (catalog V W d b c) := by
  refine ⟨p.left_base.covers,?_⟩
  intro T t r j n
  obtain ⟨a,x,o⟩ := m.outside p.left.row t r j
  obtain rfl := p.omit o n
  have v : a ∈ V.erase d := mem_erase.mpr ⟨p.dg.symm,o.hole⟩
  exact p.left.no_alarm m v (p.guard m v ((p.showW _).mpr (.inr (.inl rfl)))) t r o

theorem Mirror.localW (p : Mirror R G V W d g b c e f) (m : Data R G) :
    Local R G W (catalog V W d b c) := by
  refine ⟨p.right_base.covers,?_⟩
  intro T t r j n
  obtain ⟨a,x,o⟩ := m.outside p.right.row t r j
  have k : d ≠ a := by
    rintro rfl
    exact n ⟨_,mem_insert_of_mem (mem_insert_self _ _),by rw [o.eq];exact subset_insert _ _⟩
  have v : a ∈ W.erase d := mem_erase.mpr ⟨k.symm,o.hole⟩
  by_cases z : a ∈ V
  · exact p.right.no_alarm m v (p.flip.guard m v z) t r o
  have s (i) (m : i ∈ V) : i ≠ a ∧ i ∈ W ∨ i = b ∨ i = c := by
    rcases (p.showV _).mp m with rfl|rfl|rfl|rfl
    · exact .inl ⟨k,p.right.left.old⟩
    · exact .inl ⟨fun h => z (h ▸ m),(p.showW _).mpr (.inr (.inl rfl))⟩
    · exact .inr (.inl rfl)
    exact .inr (.inr rfl)
  have f : b ≠ x := by
    rintro rfl
    apply n
    refine ⟨V.erase c,by simp [catalog],?_⟩
    intro i u
    obtain ⟨q,y⟩ := mem_erase.mp u
    exact o.mem.mpr (((s _ y).imp_right (fun k => k.resolve_right q)).symm)
  have h : c ≠ x := by
    rintro rfl
    apply n
    refine ⟨V.erase b,by simp [catalog],?_⟩
    intro i u
    obtain ⟨q,y⟩ := mem_erase.mp u
    exact o.mem.mpr (((s _ y).imp_right (fun k => k.resolve_left q)).symm)
  exact .inl (pair_clear p.right.left p.right.right p.right.diff o k f h)

end Sauer.Rigidity
