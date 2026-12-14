/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PredatorPreyTrees.RateLaw
public import BGW.BranchingRandomWalk.CriticalDaryProgenyEstimates
public import BGW.BranchingRandomWalk.SubcriticalProgenyEstimates

/-!
# Helper results for `Proposition10i`

This module identifies the killed-walk notation of the paper with the library's surviving
progeny, and transfers the uniform critical deterministic `d`-ary tail estimate.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Function
open scoped ENNReal NNReal BigOperators

namespace PredatorPreyTrees.Proposition10

open BGW.LocallyFinite BGW.BranchingRandomWalk
open PredatorPreyTrees

/-- The critical rate in the paper is the library's shared-shift critical rate. -/
theorem criticalRate_eq_sharedShiftCriticalRate (d : ℕ) :
    criticalRate d = sharedShiftCriticalRate d := by
  simp [criticalRate, sharedShiftCriticalRate]

/-- The critical exponent in the paper is the library's shared-shift critical tilt. -/
theorem rhoStar_eq_sharedShiftCriticalTilt (d : ℕ) :
    rhoStar d = sharedShiftCriticalTilt d := by
  rw [rhoStar, sharedShiftCriticalTilt_eq, criticalRate_eq_sharedShiftCriticalRate]

/-- The critical deterministic `d`-ary chase--escape reproduction law is the library's law. -/
theorem daryReproductionLaw_eq_critical (d : ℕ) (hd : 2 ≤ d) :
    chaseEscapeReproductionLaw (Measure.dirac d) (criticalRate d) =
      sharedShiftCriticalDaryLaw d hd := by
  have hpos : 0 < criticalRate d := by
    rw [criticalRate_eq_sharedShiftCriticalRate]
    apply sharedShiftCriticalRate_pos
    norm_num
    exact_mod_cast (show 1 < d by omega)
  have hshared : 0 < sharedShiftCriticalRate d := by
    rwa [← criticalRate_eq_sharedShiftCriticalRate]
  unfold chaseEscapeReproductionLaw sharedShiftCriticalDaryLaw
  simp only [hshared, ↓reduceDIte, criticalRate_eq_sharedShiftCriticalRate]

/-- The larger subcritical root in the paper is the library's larger root. -/
theorem rhoPlus_eq_sharedShiftRhoPlus (d : ℕ) (lam : ℝ) :
    rhoPlus d lam = sharedShiftRhoPlus d lam := by
  simp [rhoPlus, discriminant, sharedShiftRhoPlus]

/-- The smaller subcritical root in the paper is the library's smaller root. -/
theorem rhoMinus_eq_sharedShiftRhoMinus (d : ℕ) (lam : ℝ) :
    rhoMinus d lam = sharedShiftRhoMinus d lam := by
  simp [rhoMinus, discriminant, sharedShiftRhoMinus]

/-- A subcritical deterministic `d`-ary chase--escape reproduction law is the library's law. -/
theorem daryReproductionLaw_eq_subcritical (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) :
    chaseEscapeReproductionLaw (Measure.dirac d) lam =
      sharedShiftSubcriticalDaryLaw d hd lam hlam hsub := by
  unfold chaseEscapeReproductionLaw sharedShiftSubcriticalDaryLaw
  simp only [hlam, ↓reduceDIte]

/-- The set of survivors is the disjoint union over all surviving generations. -/
theorem survivors_eq_iUnion_survivingGeneration (x : ℝ) (ω : ReproductionField) :
    survivors x ω = ⋃ n : ℕ, (survivingGeneration x ω n : Set Address) := by
  classical
  ext u
  simp only [survivors, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_coe,
    mem_survivingGeneration, mem_generation]
  constructor
  · rintro ⟨hp, hs⟩
    refine ⟨u.length, ⟨hp, rfl⟩, ?_⟩
    intro k
    exact hs k (Finset.mem_range.mpr k.isLt)
  · rintro ⟨n, ⟨hp, hn⟩, hs⟩
    refine ⟨hp, ?_⟩
    intro k hk
    exact hs ⟨k, by simpa [hn] using Finset.mem_range.mp hk⟩

/-- Total killed progeny, after its usual coercion to `ℝ≥0∞`, is the library's sum of the
finite surviving-generation counts. -/
theorem killedProgeny_eq_totalSurvivingProgeny (x : ℝ) (ω : ReproductionField) :
    ((killedProgeny x ω : ℕ∞) : ℝ≥0∞) = totalSurvivingProgeny x ω := by
  unfold killedProgeny totalSurvivingProgeny
  rw [survivors_eq_iUnion_survivingGeneration, ← ENNReal.tsum_set_one]
  have hcard (n : ℕ) : ((survivingGeneration x ω n).card : ℝ≥0∞) =
      ∑' _ : ↥(survivingGeneration x ω n), (1 : ℝ≥0∞) := by simp
  simp_rw [hcard]
  rw [← ENNReal.tsum_sigma]
  have hd : Pairwise (Disjoint on
      fun n : ℕ => (survivingGeneration x ω n : Set Address)) := by
    intro m n hmn
    change Disjoint (survivingGeneration x ω m : Set Address)
      (survivingGeneration x ω n : Set Address)
    rw [Set.disjoint_left]
    intro u hum hun
    rw [Finset.mem_coe, mem_survivingGeneration, mem_generation] at hum hun
    exact hmn (hum.1.2.symm.trans hun.1.2)
  exact (((Set.unionEqSigmaOfDisjoint hd).symm).tsum_eq (fun _ => 1)).symm

/-- The real strict killed-progeny tail agrees with the library's total-surviving-progeny tail. -/
theorem killedTail_eq_totalSurvivingProgenyTail (L : Measure Reproduction)
    [IsProbabilityMeasure L] (x : ℝ) (n : ℕ) :
    killedTail L x n =
      (fieldLaw L {ω | (n : ℝ≥0∞) < totalSurvivingProgeny x ω}).toReal := by
  unfold killedTail
  have hset : {ω | (n : ℕ∞) < killedProgeny x ω} =
      {ω | (n : ℝ≥0∞) < totalSurvivingProgeny x ω} := by
    ext ω
    change ((n : ℕ∞) < killedProgeny x ω) ↔ (n : ℝ≥0∞) < totalSurvivingProgeny x ω
    rw [← killedProgeny_eq_totalSurvivingProgeny]
    exact ENat.toENNReal_lt.symm
  rw [hset]

end PredatorPreyTrees.Proposition10

namespace PredatorPreyTrees

open Proposition10 BGW.BranchingRandomWalk

/-- Proposition 10 (i), transferred from the library's uniform critical `d`-ary estimate. -/
theorem proposition_10_i_proof (d : ℕ) (hd : 2 ≤ d) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ x : ℝ, 0 ≤ x → ∀ n : ℕ, 1 ≤ n →
      killedTail (chaseEscapeReproductionLaw (Measure.dirac d) (criticalRate d)) x n *
          (n * Real.log n ^ 2) ≤
        C₂ * (x + 1) * Real.exp (rhoStar d * x) := by
  obtain ⟨C, hC, hbound⟩ := critical_dary_progeny_tail_le d hd
  refine ⟨C + 1, by linarith, ?_⟩
  intro x hx n hn
  by_cases hn1 : n = 1
  · subst n
    norm_num
    positivity
  have hn2 : 2 ≤ n := by omega
  have hden : 0 < (n : ℝ) * Real.log n ^ 2 := by
    have hnR : (1 : ℝ) < n := by exact_mod_cast hn2
    exact mul_pos (by positivity) (sq_pos_of_pos (Real.log_pos hnR))
  have htail : killedTail (chaseEscapeReproductionLaw (Measure.dirac d) (criticalRate d)) x n ≤
      C * (x + 1) * Real.exp (rhoStar d * x) / (n * Real.log n ^ 2) := by
    have hb := hbound x hx n hn2
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
    rw [ENNReal.toReal_ofReal (by positivity)] at hr
    simpa only [← killedTail_eq_totalSurvivingProgenyTail,
      ← daryReproductionLaw_eq_critical d hd, ← rhoStar_eq_sharedShiftCriticalTilt] using hr
  have hmul := mul_le_mul_of_nonneg_right htail hden.le
  rw [div_mul_cancel₀ _ hden.ne'] at hmul
  refine hmul.trans ?_
  gcongr
  linarith

end PredatorPreyTrees
