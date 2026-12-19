import DobTheorem

set_option autoImplicit false
namespace Sauer.Rigidity

/-- Formal Conjectures' conclusion with the rank and packing restrictions
    in the application of the three-weak-row theorem. -/
theorem erdos_719_three_restricted :
    ∀ r : ℕ, 2 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
      r = 3 → (∃ M, Largest (simplices H r) M ∧ (weakRows (simplices H r) M).card ≤ 3) →
      H.IsUniform r → ∃ D : Finset (Finset (Fin n)),
        H.IsCompleteHypergraphDecomposition r D ∧
          D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r _ n H q p h
  subst r
  exact erdos_719_three_weak n H h p

end Sauer.Rigidity
