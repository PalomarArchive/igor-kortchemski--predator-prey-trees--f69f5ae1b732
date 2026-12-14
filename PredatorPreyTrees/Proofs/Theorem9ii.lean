/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PredatorPreyTrees.Proofs.Theorem9i
public import BGW.BranchingRandomWalk.SubcriticalFixedStartAHZ

/-!
# Helper results for `Theorem9ii`

The subcritical statement is transported from `ahzSubcriticalFixedStartTail` through the common
killed-progeny dictionary and the explicit subcritical renewal formula.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace PredatorPreyTrees.Theorem9

open BGW.LocallyFinite BGW.BranchingRandomWalk
open Asymptotics

/-- The project's smaller root is the library's smaller shared-shift root. -/
theorem rhoMinus_eq (d : ℕ) (lam : ℝ) : rhoMinus d lam = sharedShiftRhoMinus d lam := by
  simp [rhoMinus, discriminant, sharedShiftRhoMinus]

/-- The project's `d`-ary law at a positive subcritical rate is the library's subcritical law. -/
theorem chaseEscapeLaw_eq_subcritical (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) :
    chaseEscapeReproductionLaw (Measure.dirac d) lam =
      sharedShiftSubcriticalDaryLaw d hd lam hlam hsub := by
  unfold chaseEscapeReproductionLaw
  rw [dite_eq_left hlam]
  rfl

/-- Proof of Theorem 9(ii), transported from the library's fixed-start subcritical AHZ theorem. -/
theorem theorem_9_ii_proof (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < criticalRate d) :
    ∃ h : IsProbabilityMeasure (tiltedStep
        (chaseEscapeReproductionLaw (Measure.dirac d) lam) (rhoPlus d lam)),
      ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ x : ℝ, 0 ≤ x →
        (fun n : ℕ => killedTail (chaseEscapeReproductionLaw (Measure.dirac d) lam) x n) ~[atTop]
          fun n : ℕ => C₁ * @renewalFunction _ h x * Real.exp (rhoPlus d lam * x) *
            (n : ℝ) ^ (-(rhoPlus d lam / rhoMinus d lam)) := by
  have hsub' : lam < sharedShiftCriticalRate d := by
    rwa [← criticalRate_eq]
  have hm : 1 < (offspringMean (Measure.dirac d)).toReal := by
    norm_num [offspringMean]
    exact_mod_cast (show 1 < d by omega)
  have hmean : offspringMean (Measure.dirac d) = (d : ℝ≥0∞) := by
    simp [offspringMean]
  have hdR : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hdmean : 1 < ((d : ℝ≥0∞).toReal) := by
    simpa only [ENNReal.toReal_natCast] using hdR
  let h : IsProbabilityMeasure (tiltedStep
      (chaseEscapeReproductionLaw (Measure.dirac d) lam) (rhoPlus d lam)) := by
    simp only [tiltedStep, chaseEscapeLaw_eq_subcritical d hd lam hlam hsub', rhoPlus_eq]
    apply isProbabilityMeasure_tiltedStepLaw_of_eq_one
    have hle : lam ≤ sharedShiftCriticalRate (offspringMean (Measure.dirac d)) := by
      simpa only [hmean] using hsub'.le
    simpa only [sharedShiftSubcriticalDaryLaw, hmean] using
      exponentialIntensity_sharedShiftLaw_rhoPlus (Measure.dirac d) hm hlam hle
  let _ : IsProbabilityMeasure (tiltedStepLaw
      (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub') (sharedShiftRhoPlus d lam)) := by
    simpa only [← chaseEscapeLaw_eq_subcritical d hd lam hlam hsub', ← rhoPlus_eq,
      tiltedStep] using h
  refine ⟨h, subcriticalRootConstant d hd lam hlam hsub',
    subcriticalRootConstant_pos d hd lam hlam hsub', fun x hx => ?_⟩
  have htail : (fun n : ℕ => killedTail
      (chaseEscapeReproductionLaw (Measure.dirac d) lam) x n) =
      subcriticalDaryProgenyTailStart d hd lam hlam hsub' x := by
    funext n
    simp only [killedTail_eq_totalSurviving, subcriticalDaryProgenyTailStart,
      chaseEscapeLaw_eq_subcritical d hd lam hlam hsub']
  have hR0 := stoppedRenewal_sharedShiftSubcriticalDaryLaw_eq d hd lam hlam hsub' hx
  have hR : @renewalFunction _ h x = subcriticalDaryRenewalFunction d lam x := by
    simp only [renewalFunction, tiltedStep, chaseEscapeLaw_eq_subcritical d hd lam hlam hsub',
      rhoPlus_eq]
    rw [show stoppedRenewal (tiltedStepLaw
        (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub') (sharedShiftRhoPlus d lam)) x =
        ENNReal.ofReal (subcriticalDaryRenewalFunction d lam x) from hR0]
    exact ENNReal.toReal_ofReal (subcriticalDaryRenewalFunction_pos d hd lam hlam hsub' hx).le
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (rhoPlus d lam / rhoMinus d lam) *
      killedTail (chaseEscapeReproductionLaw (Measure.dirac d) lam) x n) atTop
      (𝓝 (subcriticalRootConstant d hd lam hlam hsub' * @renewalFunction _ h x *
        Real.exp (rhoPlus d lam * x))) := by
    rw [hR, rhoPlus_eq]
    simpa only [htail, rhoMinus_eq] using
      ahzSubcriticalFixedStartTail d hd lam hlam hsub' hx
  have hroot_pos := subcriticalRootConstant_pos d hd lam hlam hsub'
  have hC_pos : 0 < subcriticalRootConstant d hd lam hlam hsub' * @renewalFunction _ h x *
      Real.exp (rhoPlus d lam * x) := by
    rw [hR, rhoPlus_eq]
    exact mul_pos (mul_pos hroot_pos
      (subcriticalDaryRenewalFunction_pos d hd lam hlam hsub' hx)) (Real.exp_pos _)
  have hminus_pos := sharedShiftRhoMinus_pos hdmean hlam hsub'
  have hminus_lt := sharedShiftRhoMinus_lt_sharedShiftRhoPlus hdmean hlam hsub'
  have hexponent_pos : 0 < rhoPlus d lam / rhoMinus d lam := by
    rw [rhoPlus_eq, rhoMinus_eq]
    exact div_pos (by linarith) hminus_pos
  have hb : Tendsto (fun n : ℕ => (n : ℝ) ^ (rhoPlus d lam / rhoMinus d lam)) atTop atTop :=
    (tendsto_rpow_atTop hexponent_pos).comp tendsto_natCast_atTop_atTop
  have hequiv := isEquivalent_mul_inv_of_tendsto
    (fun n : ℕ => killedTail (chaseEscapeReproductionLaw (Measure.dirac d) lam) x n)
    (fun n : ℕ => (n : ℝ) ^ (rhoPlus d lam / rhoMinus d lam))
    (subcriticalRootConstant d hd lam hlam hsub' * @renewalFunction _ h x *
      Real.exp (rhoPlus d lam * x)) hC_pos.ne' hb hlim
  simpa only [Real.rpow_neg (Nat.cast_nonneg _)] using hequiv

end PredatorPreyTrees.Theorem9
