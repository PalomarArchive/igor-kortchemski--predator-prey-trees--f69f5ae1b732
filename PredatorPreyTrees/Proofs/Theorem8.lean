/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PredatorPreyTrees.Proofs.CriticalKilledBirth

/-!
# Theorem 8

Extinction at the critical rate follows from Corollary 7 and finiteness of the killed walk
at the attained exponential moment.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace PredatorPreyTrees.Theorem8

/-- Theorem 8 follows from Corollary 7 and finiteness of the killed walk at the attained
exponential moment. -/
theorem of_corollary_7 (κ : Measure ℝ) [IsProbabilityMeasure κ] (hκ : κ (Set.Iic 0) = 0)
    (lam : ℝ) (hlam : 0 < lam)
    (_hφ : ∃ ε > 0, ∀ s ∈ Set.Ioo (-ε) ε, Integrable (fun k => Real.exp (s * k)) κ)
    (hmin : ∃ u > 0, Integrable (fun k => Real.exp (u * k)) κ ∧ lam * mgf κ u / u = 1)
    (_hge : ∀ u > 0, Integrable (fun k => Real.exp (u * k)) κ → 1 ≤ lam * mgf κ u / u)
    (hc₇ : ∀ (κ : Measure ℝ) [IsProbabilityMeasure κ] (_hκ : κ (Set.Iic 0) = 0)
      (lam : ℝ) (_hlam : 0 < lam),
      ∀ᵐ ω ∂baFieldLaw κ lam, BAExtinct ω ↔ (baSurvivors ω).Finite) :
    ∀ᵐ ω ∂baFieldLaw κ lam, BAExtinct ω := by
  obtain ⟨θ, hθ, hi, hmass⟩ := hmin
  filter_upwards [hc₇ κ hκ lam hlam, CriticalKilled.ae_baSurvivors_finite κ hκ hlam hθ hi hmass]
    with ω hω hf
  exact hω.mpr hf

end PredatorPreyTrees.Theorem8
