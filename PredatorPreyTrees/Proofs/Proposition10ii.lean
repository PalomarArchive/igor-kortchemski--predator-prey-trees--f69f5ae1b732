/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PredatorPreyTrees.Proofs.Proposition10i

/-!
# Helper results for `Proposition10ii`

The shared dictionary is established in `Proposition10i`; this module transfers the library's
uniform subcritical deterministic `d`-ary tail estimate.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace PredatorPreyTrees

open Proposition10 BGW.BranchingRandomWalk

/-- Proposition 10 (ii), transferred from the library's uniform subcritical `d`-ary estimate. -/
theorem proposition_10_ii_proof (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < criticalRate d) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ x : ℝ, 0 ≤ x → ∀ n : ℕ, 1 ≤ n →
      killedTail (chaseEscapeReproductionLaw (Measure.dirac d) lam) x n ≤
        C₂ * Real.exp (rhoPlus d lam * x) *
          (n : ℝ) ^ (-(rhoPlus d lam / rhoMinus d lam)) := by
  have hsub' : lam < sharedShiftCriticalRate d := by
    rwa [← criticalRate_eq_sharedShiftCriticalRate]
  obtain ⟨C, hC, hbound⟩ := subcritical_dary_progeny_tail_le d hd lam hlam hsub'
  refine ⟨C, hC, ?_⟩
  intro x hx n hn
  have hb := hbound x hx n hn
  unfold subcriticalDaryProgenyTailStart at hb
  simpa only [← killedTail_eq_totalSurvivingProgenyTail,
    ← daryReproductionLaw_eq_subcritical d hd lam hlam hsub',
    ← rhoPlus_eq_sharedShiftRhoPlus, ← rhoMinus_eq_sharedShiftRhoMinus, neg_div] using hb

end PredatorPreyTrees
