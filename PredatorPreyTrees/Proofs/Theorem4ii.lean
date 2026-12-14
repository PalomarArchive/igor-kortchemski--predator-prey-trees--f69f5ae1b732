/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PredatorPreyTrees.Proofs.Theorem4i
public import PredatorPreyTrees.Proofs.Theorem9ii

/-!
# Helper results for `Theorem4ii`

The subcritical statement follows from the deterministic-tree tail identity and Theorem 9(ii),
after identifying the two forms of the exponent.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal
open BGW.LocallyFinite BGW.BranchingRandomWalk

namespace PredatorPreyTrees.Theorem4

/-- The ratio of the shared-shift roots is the stated subcritical exponent. -/
theorem rhoPlus_div_rhoMinus (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < criticalRate d) :
    rhoPlus d lam / rhoMinus d lam = subcriticalExponent d lam := by
  have hdR : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hminus : 0 < rhoMinus d lam := by
    rw [Theorem9.rhoMinus_eq]
    apply sharedShiftRhoMinus_pos (d := (d : ℝ≥0∞))
    · simpa only [ENNReal.toReal_natCast] using hdR
    · exact hlam
    · rwa [← Theorem9.criticalRate_eq]
  have hs : Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) ^ 2 =
      (d : ℝ) * ((d : ℝ) - 1) := Real.sq_sqrt (by positivity)
  have hfirst : 0 < 2 * (d : ℝ) - 1 -
      2 * Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) - lam := by
    unfold criticalRate at hsub
    linarith
  have hsecond : 0 < 2 * (d : ℝ) - 1 +
      2 * Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) - lam := by
    have := Real.sqrt_nonneg ((d : ℝ) * ((d : ℝ) - 1))
    linarith
  have hΔ : 0 ≤ discriminant d lam := by
    have hp := mul_pos hfirst hsecond
    unfold discriminant
    nlinarith [hp, hs]
  have hprod : rhoPlus d lam * rhoMinus d lam = ((d : ℝ) - 1) * lam := by
    have hsΔ := Real.sq_sqrt hΔ
    unfold discriminant at hsΔ
    unfold rhoPlus rhoMinus discriminant
    linear_combination (-1 / 4 : ℝ) * hsΔ
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have hK : ((d : ℝ) - 1) * lam ≠ 0 := mul_ne_zero hd1 hlam.ne'
  calc
    _ = rhoPlus d lam ^ 2 / (((d : ℝ) - 1) * lam) := by
      field_simp [hminus.ne', hK]
      linear_combination -rhoPlus d lam * hprod
    _ = _ := by
      unfold subcriticalExponent
      rw [show 1 - lam + Real.sqrt (discriminant d lam) = 2 * rhoPlus d lam by
        unfold rhoPlus
        ring]
      field_simp [hK]
      ring

/-- Proof of Theorem 4(ii), using Corollary 2 and the subcritical case of Theorem 9. -/
theorem theorem_4_ii_proof (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < criticalRate d) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ μ : Measure ChaseEscapePath,
      IsChaseEscapeLaw (daryTree d) lam {[]} μ →
        (fun n : ℕ => infectedTail μ n) ~[atTop]
          fun n : ℕ => C₁ * (n : ℝ) ^ (-subcriticalExponent d lam) := by
  obtain ⟨h, C, hC, h9⟩ := Theorem9.theorem_9_ii_proof d hd lam hlam hsub
  refine ⟨C, hC, fun μ hμ => ?_⟩
  have hleft : (fun n : ℕ => infectedTail μ n) = fun n : ℕ =>
      killedTail (chaseEscapeReproductionLaw (Measure.dirac d) lam) 0 n := by
    funext n
    exact infectedTail_eq_killedTail d lam hlam μ hμ n
  rw [hleft]
  have hR : @renewalFunction _ h 0 = 1 := by
    unfold renewalFunction
    rw [stoppedRenewal_zero]
    simp
  refine (h9 0 le_rfl).congr_right (Eventually.of_forall fun n => ?_)
  simp only [hR, mul_zero, Real.exp_zero, mul_one, rhoPlus_div_rhoMinus d hd lam hlam hsub]

end PredatorPreyTrees.Theorem4
