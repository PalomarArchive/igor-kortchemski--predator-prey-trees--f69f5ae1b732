/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PredatorPreyTrees.Proofs.Theorem1
public import PredatorPreyTrees.Proofs.Corollary2
public import PredatorPreyTrees.Proofs.Theorem9i
public import BGW.BranchingRandomWalk.CriticalDaryAHZAuxWeights

/-!
# Helper results for `Theorem4i`

The Galton--Watson tree with a Dirac offspring law is deterministic.  We use this to transfer
the infected-vertex tail to the killed-progeny tail, and then normalize Theorem 9 at the origin.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal
open BGW.LocallyFinite BGW.BranchingRandomWalk

namespace PredatorPreyTrees.Theorem4

/-- Dirac offspring produces the deterministic regular tree. -/
theorem bienaymeLaw_dirac (d : ℕ) :
    bienaymeLaw (Measure.dirac d) = Measure.dirac (daryTree d) := by
  simp [bienaymeLaw, offspringFieldLaw, daryTree, Measure.map_dirac' measurable_prune]

/-- Measurability of the total infected count. -/
private lemma measurable_infectedCount : Measurable (infectedCount : ChaseEscapePath → ℕ∞) := by
  exact measurable_encard.comp measurable_chaseEscapeEverInfected

/-- The fixed-tree clock coupling is measurable in its clocks. -/
private lemma measurable_couplingPath (T : Tree) (x : ℝ) :
    Measurable (couplingPath T x) := by
  rw [← Theorem1.clockPath_eq_couplingPath]
  exact measurable_chaseEscapeClockPath T {[]} x

/-- The infected count depends measurably on the tree and clock field. -/
private lemma measurable_infectedCount_prod :
    Measurable (fun p : Tree × (Address → ℝ × ℝ) =>
      infectedCount (couplingPath p.1 0 p.2)) := by
  classical
  have hpth : (fun p : Tree × (Address → ℝ × ℝ) =>
      everInfected (couplingPath p.1 0 p.2)) =
      (fun p => chaseEscapeClockSurviving p.1 {[]} 0 p.2) := by
    funext p
    rw [← Theorem1.clockPath_eq_couplingPath]
    exact chaseEscapeEverInfected_eq_surviving p.1 {[]} 0 p.2
  have hever : Measurable (fun p : Tree × (Address → ℝ × ℝ) =>
      everInfected (couplingPath p.1 0 p.2)) := by
    rw [hpth]
    apply Measurable.of_eval
    intro u
    apply measurableSet_setOfPred.mp
    change MeasurableSet {p : Tree × (Address → ℝ × ℝ) |
      chaseEscapeSurvives p.1 {[]} 0 p.2 u}
    rw [show {p : Tree × (Address → ℝ × ℝ) |
        chaseEscapeSurvives p.1 {[]} 0 p.2 u} =
        {p | Present p.1 u ∧ GapNonneg 0 p.2 u} by
      ext p
      exact Theorem1.survives_iff_gapNonneg p.1 0 p.2 u]
    apply MeasurableSet.inter ((measurableSet_present u).preimage measurable_fst)
    have hG (v : Address) : MeasurableSet {c : Address → ℝ × ℝ | 0 ≤ gapWalk 0 c v} := by
      exact measurableSet_le measurable_const (by fun_prop [gapWalk, recoveryWalk, infectionWalk])
    have hset : {p : Tree × (Address → ℝ × ℝ) | GapNonneg 0 p.2 u} =
        ⋂ k : Fin (u.length + 1), {p | 0 ≤ gapWalk 0 p.2 (u.take k.val)} := by
      ext p
      simp only [GapNonneg, Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h k => h k.val (Finset.mem_range.mpr k.isLt),
        fun h k hk => h ⟨k, Finset.mem_range.mp hk⟩⟩
    change MeasurableSet {p : Tree × (Address → ℝ × ℝ) | GapNonneg 0 p.2 u}
    rw [hset]
    exact MeasurableSet.iInter fun k => (hG (u.take k.val)).preimage measurable_snd
  exact measurable_encard.comp hever

/-- On a regular tree, the infected tail is the killed-progeny tail at the origin. -/
theorem infectedTail_eq_killedTail (d : ℕ) (lam : ℝ) (hlam : 0 < lam)
    (μ : Measure ChaseEscapePath)
    (hμ : IsChaseEscapeLaw (daryTree d) lam {[]} μ) (n : ℕ) :
    infectedTail μ n = killedTail (chaseEscapeReproductionLaw (Measure.dirac d) lam) 0 n := by
  let s : Set ℕ∞ := {k | (n : ℕ∞) < k}
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let _ : IsProbabilityMeasure (clockLaw lam) := by
    unfold clockLaw chaseEscapeClockFieldLaw
    rw [dite_eq_left hlam]
    infer_instance
  have hμs (s : Set ℕ∞) : μ {X | infectedCount X ∈ s} =
      clockLaw lam {c | infectedCount (couplingPath (daryTree d) 0 c) ∈ s} := by
    change μ (infectedCount ⁻¹' s) = clockLaw lam
      ((fun c => infectedCount (couplingPath (daryTree d) 0 c)) ⁻¹' s)
    rw [Theorem1.coupling_law (daryTree d) lam hlam μ hμ]
    have he := Measure.map_apply (measurable_couplingPath (daryTree d) 0)
      (measurable_infectedCount MeasurableSet.of_discrete :
        MeasurableSet {X | infectedCount X ∈ s}) (μ := clockLaw lam)
    rw [he]
    rfl
  have hprod (s : Set ℕ∞) :
      ((bienaymeLaw (Measure.dirac d)).prod (clockLaw lam))
          {p | infectedCount (couplingPath p.1 0 p.2) ∈ s} =
        clockLaw lam {c | infectedCount (couplingPath (daryTree d) 0 c) ∈ s} := by
    rw [bienaymeLaw_dirac, Measure.dirac_prod,
      Measure.map_apply measurable_prodMk_left]
    · rfl
    · exact measurable_infectedCount_prod MeasurableSet.of_discrete
  unfold infectedTail killedTail
  apply congrArg ENNReal.toReal
  change μ {X | infectedCount X ∈ s} =
    fieldLaw (chaseEscapeReproductionLaw (Measure.dirac d) lam)
      {ω | killedProgeny 0 ω ∈ s}
  rw [hμs, ← hprod]
  exact (Corollary2.count_laws (Measure.dirac d) lam hlam 0 le_rfl).2 s

/-- Proof of Theorem 4(i), using Corollary 2 and the critical case of Theorem 9. -/
theorem theorem_4_i_proof (d : ℕ) (hd : 2 ≤ d) (μ : Measure ChaseEscapePath)
    (hμ : IsChaseEscapeLaw (daryTree d) (criticalRate d) {[]} μ) :
    (fun n : ℕ => infectedTail μ n) ~[atTop]
      fun n : ℕ => (1 + Real.sqrt (d / (d - 1))) * (1 / (n * Real.log n ^ 2)) := by
  obtain ⟨h, h9⟩ := Theorem9.theorem_9_i_proof d hd
  have hleft : (fun n : ℕ => infectedTail μ n) = fun n : ℕ =>
      killedTail (chaseEscapeReproductionLaw (Measure.dirac d) (criticalRate d)) 0 n := by
    funext n
    exact infectedTail_eq_killedTail d (criticalRate d) (Theorem9.criticalRate_pos d hd) μ hμ n
  rw [hleft]
  have hR : @renewalFunction _ h 0 = 1 := by
    unfold renewalFunction
    rw [stoppedRenewal_zero]
    simp
  have hm : 1 < (offspringMean (Measure.dirac d)).toReal := by
    norm_num [offspringMean]
    exact_mod_cast (show 1 < d by omega)
  have hmean : offspringMean (Measure.dirac d) = (d : ℝ≥0∞) := by
    simp [offspringMean]
  have hU0 := lintegral_exp_sharedShiftCriticalTilt_mul_firstNegativeUndershoot
    (Measure.dirac d) hm
  simp only [hmean] at hU0
  have hU : @undershootTransform _ h (rhoStar d) =
      (1 + sharedShiftCriticalRate d) / (2 * sharedShiftCriticalRate d) := by
    simp only [undershootTransform, tiltedStep, Theorem9.daryLaw_critical_eq d hd,
      Theorem9.rhoStar_eq]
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
        have := sharedShiftCriticalRate_pos (d := (d : ℝ≥0∞)) (by
          have hdR : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
          simpa only [ENNReal.toReal_natCast] using hdR)
        positivity)
  have hUsub : @undershootTransform _ h (rhoStar d) - 1 =
      (1 - sharedShiftCriticalRate d) / (2 * sharedShiftCriticalRate d) := by
    rw [hU]
    have hrate := sharedShiftCriticalRate_pos (d := (d : ℝ≥0∞)) (by
      have hdR : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
      simpa only [ENNReal.toReal_natCast] using hdR)
    field_simp
    ring
  have hcoef : (1 / ((d : ℝ) - 1)) *
      ((1 - sharedShiftCriticalRate d) / (2 * sharedShiftCriticalRate d)) =
      1 + Real.sqrt ((d : ℝ) / ((d : ℝ) - 1)) := by
    calc
      _ = (1 - sharedShiftCriticalRate d) /
          (2 * sharedShiftCriticalRate d * ((d : ℝ) - 1)) := by
        have hdR : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
        have hrate := sharedShiftCriticalRate_pos (d := (d : ℝ≥0∞)) (by
          simpa only [ENNReal.toReal_natCast] using hdR)
        have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
        field_simp [hrate.ne', hd1]
      _ = _ := CriticalDaryAHZAux.criticalDary_root_coefficient d hd
  refine (h9 0 le_rfl).congr_right (Eventually.of_forall fun n => ?_)
  simpa only [hR, mul_zero, Real.exp_zero, mul_one, one_mul, hUsub] using
    congrArg (fun c : ℝ => c * (1 / ((n : ℝ) * Real.log n ^ 2))) hcoef


end PredatorPreyTrees.Theorem4
