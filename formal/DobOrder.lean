import DobSquare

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

structure Orderly (R G : Family α) (tip : Finset α → α) : Prop where
  middle : ∀ {V W L}, Peers R G tip V W → L ∈ R → Middle R G L → tip V ≠ tip L
  small : ∀ {V W L}, Peers R G tip V W → Peers R G tip V L → W ≠ L →
    marks R G V ⊆ marks R G W ∪ marks R G L
  unique : ∀ {V W S L}, CornerPair R G tip V W → CornerPair R G tip S L →
    (V = S ∧ W = L) ∨ (V = L ∧ W = S)

theorem Data.fresh (m : Data R G) (v : V ∈ R) (u : Owner T V a x)
    (j : W ∈ contacts R T) (k : T ∈ G) (r : T ∉ R) (n : V ≠ W) : x ∉ W := by
  obtain ⟨i,w⟩ := in_contact.mp j
  obtain ⟨b,y,e⟩ := m.outside i k r w
  intro z
  have g : x = b := ((back e).mem.mp z).resolve_right (fun k => u.new k.2)
  subst b
  exact n (m.maximum.2.1 _ v _ i (u.new_inj (back e)))

theorem Orderly.full (f : Orderly R G tip) (z : Hidden R G tip T) (m : Tops R G tip)
    (j : V ∈ classAt R G tip T (.some h)) (k : W ∈ classAt R G tip T (.some h))
    (q : Peers R G tip V W) (u : Owner T V a x) (t : x ∈ marks R G V)
    (l : S ∈ classAt R G tip T (.some h)) (v : S ≠ V) (w : S ≠ W) : FullRow R G S := by
  have i := (in_contact.mp (on_class.mp l).1).1
  have e := (member_tip j).trans (member_tip l).symm
  have s : ¬Middle R G S := fun r => f.middle q i r e
  have r : ¬Dual R G S := by
    intro b
    have d := f.small q ⟨q.left,i,v.symm,q.small,b,e⟩ w.symm t
    rcases mem_union.mp d with y|y
    · exact m.toData.fresh q.left u (on_class.mp k).1 z.1 z.notin q.distinct (mark_sub y)
    exact m.toData.fresh q.left u (on_class.mp l).1 z.1 z.notin v.symm (mark_sub y)
  have := m.many _ i
  have := m.toData.card i
  unfold Middle at s
  unfold Dual at r
  unfold FullRow
  omega

theorem Orderly.pair (f : Orderly R G tip) (z : Hidden R G tip T) (m : Tops R G tip) :
    ∃ V W, CornerPair R G tip V W ∧ AtCorner R G V W T := by
  obtain ⟨h,V,W,j,k,s,r,n,m'⟩ := z.two m
  obtain ⟨a,c,x,P,u,l,p⟩ := z.pointer m j s
  obtain ⟨b,d,y,Q,v,o,q⟩ := z.pointer m k r
  have w : Peers R G tip V W := ⟨p.row,q.row,n,
    (m.requires z.1 z.notin z.tag (z.out m.toData) (on_class.mp j).1 s).1,
    (m.requires z.1 z.notin z.tag (z.out m.toData) (on_class.mp k).1 r).1,
    (member_tip j).trans (member_tip k).symm⟩
  have t (L) (i : L ∈ classAt R G tip T (.some h)) := f.full z m j k w u (show x ∈ marks R G V by rw [l];simp) i
  obtain ⟨rfl,rfl⟩ : c = b ∧ d = a :=
    Classical.byContradiction fun g => m' (z.compatible m n p q t g)
  exact ⟨V,W,w.crisscross m u v l o⟩

theorem Orderly.double (f : Orderly R G tip) (m : Tops R G tip)
    (g : Residue M F U R G) : Saves M F 2 := by
  by_cases y : AllTops R G tip
  · exact g.all_tops m y
  unfold AllTops at y
  push Not at y
  obtain ⟨T,t,z⟩ := y
  obtain ⟨V,W,j,_⟩ := f.pair ⟨t,z⟩ m
  refine (j.rect m ?_).done g
  intro P k
  obtain ⟨X,Y,p,q⟩ := f.pair k m
  rcases f.unique j p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact q
  exact q.flip

end Sauer.Rigidity
