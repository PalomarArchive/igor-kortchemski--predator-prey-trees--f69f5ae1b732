/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PredatorPreyTrees.RateLaw
public import BGW.BranchingRandomWalk.CriticalDaryAHZ
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Helper results for `Theorem9i`

This module identifies the project's killed-walk notation with the library's fixed-start AHZ
notation and derives the critical asymptotic from `ahzCriticalDaryFixedStartTail`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace PredatorPreyTrees.Theorem9

open BGW.LocallyFinite BGW.BranchingRandomWalk
open Asymptotics

/-- The project's critical rate is the library's critical shared-shift rate. -/
theorem criticalRate_eq (d : ℕ) : criticalRate d = sharedShiftCriticalRate d := by
  simp [criticalRate, sharedShiftCriticalRate]

/-- The project's critical tilt is the library's critical shared-shift tilt. -/
theorem rhoStar_eq (d : ℕ) : rhoStar d = sharedShiftCriticalTilt d := by
  rw [rhoStar, sharedShiftCriticalTilt_eq]
  simp [criticalRate, sharedShiftCriticalRate]

/-- The project's larger root is the library's larger shared-shift root. -/
theorem rhoPlus_eq (d : ℕ) (lam : ℝ) : rhoPlus d lam = sharedShiftRhoPlus d lam := by
  simp [rhoPlus, discriminant, sharedShiftRhoPlus]

private lemma one_lt_offspringMean_dirac (d : ℕ) (hd : 2 ≤ d) :
    1 < (offspringMean (Measure.dirac d)).toReal := by
  norm_num [offspringMean]
  exact_mod_cast (show 1 < d by omega)

/-- The critical rate of a `d`-ary law with `d ≥ 2` is positive. -/
theorem criticalRate_pos (d : ℕ) (hd : 2 ≤ d) : 0 < criticalRate d := by
  rw [criticalRate_eq]
  apply sharedShiftCriticalRate_pos
  have hdR : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  simpa only [ENNReal.toReal_natCast] using hdR

/-- The critical project `d`-ary law is the library's critical deterministic law. -/
theorem daryLaw_critical_eq (d : ℕ) (hd : 2 ≤ d) :
    chaseEscapeReproductionLaw (Measure.dirac d) (criticalRate d) = sharedShiftCriticalDaryLaw d hd := by
  unfold chaseEscapeReproductionLaw
  rw [dite_eq_left (criticalRate_pos d hd)]
  rfl

/-- The two definitions of total killed progeny agree after the canonical extended-cardinal
coercion. -/
theorem killedProgeny_eq_totalSurvivingProgeny (x : ℝ) (ω : ReproductionField) :
    ENat.toENNReal (killedProgeny x ω) = totalSurvivingProgeny x ω := by
  unfold killedProgeny
  rw [ChaseEscapeCTMCAux.encard_eq_tsum_length]
  unfold totalSurvivingProgeny
  apply tsum_congr
  intro n
  have hset : {u ∈ survivors x ω | u.length = n} =
      (survivingGeneration x ω n : Set Address) := by
    ext u
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_survivingGeneration, mem_generation]
    constructor
    · rintro ⟨hu, hn⟩
      exact ⟨⟨hu.1, hn⟩, fun k => hu.2 k (Finset.mem_range.mpr k.isLt)⟩
    · rintro ⟨⟨hp, hn⟩, hs⟩
      exact ⟨⟨hp, fun k hk => hs ⟨k, Finset.mem_range.mp hk⟩⟩, hn⟩
  rw [hset]
  simp

/-- The project's killed tail is the strict tail of the library's total surviving progeny. -/
theorem killedTail_eq_totalSurviving (L : Measure Reproduction) [IsProbabilityMeasure L]
    (x : ℝ) (n : ℕ) :
    killedTail L x n =
      (fieldLaw L {ω | (n : ℝ≥0∞) < totalSurvivingProgeny x ω}).toReal := by
  unfold killedTail
  apply congrArg ENNReal.toReal
  apply congrArg (fieldLaw L)
  ext ω
  change (n : ℕ∞) < killedProgeny x ω ↔ (n : ℝ≥0∞) < totalSurvivingProgeny x ω
  rw [← killedProgeny_eq_totalSurvivingProgeny]
  exact_mod_cast Iff.rfl

/-- Conversion of a nonzero normalized limit into asymptotic equivalence. -/
theorem isEquivalent_mul_inv_of_tendsto (a b : ℕ → ℝ) (c : ℝ) (hc : c ≠ 0)
    (hb : Tendsto b atTop atTop)
    (hlim : Tendsto (fun n => b n * a n) atTop (𝓝 c)) :
    a ~[atTop] fun n => c * (b n)⁻¹ := by
  have hb0 : ∀ᶠ n in atTop, b n ≠ 0 :=
    (hb.eventually_gt_atTop 0).mono fun _ hn => ne_of_gt hn
  apply (isEquivalent_iff_tendsto_one (hb0.mono fun _ hn =>
    mul_ne_zero hc (inv_ne_zero hn))).2
  have ht := hlim.div_const c
  rw [div_self hc] at ht
  apply ht.congr'
  filter_upwards [hb0] with n hn
  simp only [Pi.div_apply]
  field_simp

/-- `n log(n)²` tends to infinity through natural values. -/
theorem tendsto_nat_mul_log_sq : Tendsto (fun n : ℕ => (n : ℝ) * Real.log n ^ 2) atTop atTop := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp hn
  exact hn.atTop_mul_atTop₀ (by
    simpa only [pow_two] using hlog.atTop_mul_atTop₀ hlog)

/-- Proof of Theorem 9(i), transported from the library's fixed-start critical AHZ theorem. -/
theorem theorem_9_i_proof (d : ℕ) (hd : 2 ≤ d) :
    ∃ h : IsProbabilityMeasure (tiltedStep (chaseEscapeReproductionLaw (Measure.dirac d) (criticalRate d)) (rhoStar d)),
      ∀ x : ℝ, 0 ≤ x →
        (fun n : ℕ => killedTail (chaseEscapeReproductionLaw (Measure.dirac d) (criticalRate d)) x n) ~[atTop]
          fun n : ℕ => (1 / ((d : ℝ) - 1)) *
            @renewalFunction _ h x * Real.exp (rhoStar d * x) *
            (@undershootTransform _ h (rhoStar d) - 1) * (1 / (n * Real.log n ^ 2)) := by
  have hm := one_lt_offspringMean_dirac d hd
  have hdR : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hmean : offspringMean (Measure.dirac d) = (d : ℝ≥0∞) := by
    simp [offspringMean]
  let h : IsProbabilityMeasure (tiltedStep (chaseEscapeReproductionLaw (Measure.dirac d) (criticalRate d)) (rhoStar d)) := by
    simp only [tiltedStep, daryLaw_critical_eq d hd, rhoStar_eq]
    apply isProbabilityMeasure_tiltedStepLaw_of_eq_one
    simpa only [sharedShiftCriticalDaryLaw, hmean] using
      exponentialIntensity_sharedShiftLaw_criticalTilt (Measure.dirac d) hm
  let _ : IsProbabilityMeasure (tiltedStepLaw (sharedShiftCriticalDaryLaw d hd)
      (sharedShiftCriticalTilt d)) := by
    simpa only [← daryLaw_critical_eq d hd, ← rhoStar_eq, tiltedStep] using h
  refine ⟨h, fun x hx => ?_⟩
  have htail : (fun n : ℕ => killedTail (chaseEscapeReproductionLaw (Measure.dirac d) (criticalRate d)) x n) =
      criticalDaryProgenyTailStart d hd x := by
    funext n
    simp only [killedTail_eq_totalSurviving, criticalDaryProgenyTailStart,
      daryLaw_critical_eq d hd]
  have hlim : Tendsto (fun n : ℕ => (n * Real.log n ^ 2) *
      killedTail (chaseEscapeReproductionLaw (Measure.dirac d) (criticalRate d)) x n) atTop
      (𝓝 (criticalDaryFixedStartWeight d x)) := by
    simp only [htail]
    exact ahzCriticalDaryFixedStartTail d hd hx
  have hU0 := lintegral_exp_sharedShiftCriticalTilt_mul_firstNegativeUndershoot
    (Measure.dirac d) hm
  have hR0 := stoppedRenewal_sharedShiftCritical_eq (Measure.dirac d) hm hx
  simp only [hmean] at hU0 hR0
  have hU : @undershootTransform _ h (rhoStar d) =
      (1 + sharedShiftCriticalRate d) / (2 * sharedShiftCriticalRate d) := by
    simp only [undershootTransform, tiltedStep, daryLaw_critical_eq d hd, rhoStar_eq]
    have hInt := integral_toReal
      (μ := Measure.infinitePi (fun _ : ℕ =>
        tiltedStepLaw (sharedShiftCriticalDaryLaw d hd) (sharedShiftCriticalTilt d)))
      (f := fun ξ : ℕ → ℝ => ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d *
        firstNegativeUndershoot (walkPositions 0 ξ))))
      ((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul (measurable_firstNegativeUndershoot_walkPositions 0)))).aemeasurable)
      (by simp)
    calc
      _ = (∫⁻ ξ, ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d *
          firstNegativeUndershoot (walkPositions 0 ξ)))
          ∂Measure.infinitePi (fun _ : ℕ =>
            tiltedStepLaw (sharedShiftCriticalDaryLaw d hd) (sharedShiftCriticalTilt d))).toReal := by
        simpa only [ENNReal.toReal_ofReal (Real.exp_nonneg _)] using hInt
      _ = (ENNReal.ofReal ((1 + sharedShiftCriticalRate d) /
          (2 * sharedShiftCriticalRate d))).toReal := by
        congr 1
      _ = _ := ENNReal.toReal_ofReal (by
        have := sharedShiftCriticalRate_pos (d := (d : ℝ≥0∞)) (by simpa only [ENNReal.toReal_natCast] using hdR)
        positivity)
  have hR : @renewalFunction _ h x =
      1 + (1 + sharedShiftCriticalRate d) * x / 2 := by
    simp only [renewalFunction, tiltedStep, daryLaw_critical_eq d hd, rhoStar_eq]
    rw [show stoppedRenewal (tiltedStepLaw (sharedShiftCriticalDaryLaw d hd)
        (sharedShiftCriticalTilt d)) x = ENNReal.ofReal
        (1 + (1 + sharedShiftCriticalRate d) * x / 2) from by
      simpa only [sharedShiftCriticalDaryLaw] using hR0]
    apply ENNReal.toReal_ofReal
    have := sharedShiftCriticalRate_pos (d := (d : ℝ≥0∞)) (by simpa only [ENNReal.toReal_natCast] using hdR)
    positivity
  have hUsub : @undershootTransform _ h (rhoStar d) - 1 =
      (1 - sharedShiftCriticalRate d) / (2 * sharedShiftCriticalRate d) := by
    rw [hU]
    have hrate := sharedShiftCriticalRate_pos (d := (d : ℝ≥0∞)) (by simpa only [ENNReal.toReal_natCast] using hdR)
    field_simp
    ring
  have hweight : criticalDaryFixedStartWeight d x =
      (1 / ((d : ℝ) - 1)) * @renewalFunction _ h x * Real.exp (rhoStar d * x) *
        (@undershootTransform _ h (rhoStar d) - 1) := by
    rw [criticalDaryFixedStartWeight, ite_eq_left hx, hR, hUsub, rhoStar_eq]
    have hrate := sharedShiftCriticalRate_pos (d := (d : ℝ≥0∞))
      (by simpa only [ENNReal.toReal_natCast] using hdR)
    have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hrate.ne', hd1]
  have hweight_pos : 0 < criticalDaryFixedStartWeight d x := by
    rw [criticalDaryFixedStartWeight, ite_eq_left hx]
    have hrate := sharedShiftCriticalRate_pos (d := (d : ℝ≥0∞)) (by simpa only [ENNReal.toReal_natCast] using hdR)
    have htilt := sharedShiftCriticalTilt_pos (d := (d : ℝ≥0∞)) (by simpa only [ENNReal.toReal_natCast] using hdR)
    rw [sharedShiftCriticalTilt_eq] at htilt
    have hrate_lt_one : sharedShiftCriticalRate (d : ℝ≥0∞) < 1 := by linarith
    have hone : 0 < 1 - sharedShiftCriticalRate (d : ℝ≥0∞) := by linarith
    positivity
  have hequiv := isEquivalent_mul_inv_of_tendsto
    (fun n : ℕ => killedTail (chaseEscapeReproductionLaw (Measure.dirac d) (criticalRate d)) x n)
    (fun n : ℕ => (n : ℝ) * Real.log n ^ 2) (criticalDaryFixedStartWeight d x)
    hweight_pos.ne' tendsto_nat_mul_log_sq hlim
  simpa only [one_div, hweight] using hequiv

end PredatorPreyTrees.Theorem9
