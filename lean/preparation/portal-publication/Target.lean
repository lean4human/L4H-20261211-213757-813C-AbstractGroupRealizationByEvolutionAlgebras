import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (k : Type*) [Field k],
    let coordinates (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) k) :
        (Fin n × Fin n) ⊕ Unit → k :=
      let matrix : Matrix (Fin n) (Fin n) k := g
      fun coordinate =>
        match coordinate with
        | Sum.inl ij => matrix ij.1 ij.2
        | Sum.inr _ => (Matrix.det matrix)⁻¹
    ∀ (n : ℕ) (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)),
      (∃ equations : Set (MvPolynomial ((Fin n × Fin n) ⊕ Unit) k),
        ∀ g : Matrix.GeneralLinearGroup (Fin n) k,
          g ∈ G ↔ ∀ p ∈ equations, MvPolynomial.eval (coordinates n g) p = 0) →
      ∃ (d : ℕ) (μ : (Fin d → k) →ₗ[k] (Fin d → k) →ₗ[k] (Fin d → k)),
        (∀ x y, μ x y = μ y x) ∧
        (∃ b : Module.Basis (Fin d) k (Fin d → k),
          ∀ i j, i ≠ j → μ (b i) (b j) = 0) ∧
        ∃ f : G →* ((Fin d → k) ≃ₗ[k] (Fin d → k)),
          Function.Injective f ∧
          ∀ g : (Fin d → k) ≃ₗ[k] (Fin d → k),
            (∃ h : G, f h = g) ↔ ∀ x y, g (μ x y) = μ (g x) (g y)
