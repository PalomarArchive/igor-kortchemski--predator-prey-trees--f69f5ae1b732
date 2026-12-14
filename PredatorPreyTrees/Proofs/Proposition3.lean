/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PredatorPreyTrees.Proofs.CriticalKilled
public import PredatorPreyTrees.Proofs.Theorem1

/-!
# Proposition 3

The critical shared-shift law has finite killed progeny almost surely, and Proposition 3
follows from Corollary 2.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter BGW.Probability
open scoped ENNReal

namespace PredatorPreyTrees.Proposition3

open BGW.LocallyFinite BGW.BranchingRandomWalk

/-- The critical shared-shift law has finite killed progeny. -/
theorem ae_killedProgeny (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : 1 < (offspringMean ν).toReal) :
    ∀ᵐ ω ∂fieldLaw (chaseEscapeReproductionLaw ν (criticalRate (offspringMean ν).toReal)),
      killedProgeny 0 ω ≠ ⊤ := by
  let d := offspringMean ν
  let lamc := sharedShiftCriticalRate d
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure (expMeasure lamc) :=
    isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos hmean)
  change ∀ᵐ ω ∂fieldLaw (chaseEscapeReproductionLaw ν lamc), killedProgeny 0 ω ≠ ⊤
  have hlamc : 0 < lamc := sharedShiftCriticalRate_pos hmean
  have hL : chaseEscapeReproductionLaw ν lamc =
      sharedShiftLaw ν (expMeasure 1) (expMeasure lamc) := by
    simp only [chaseEscapeReproductionLaw, dite_eq_left hlamc]
  let L := sharedShiftLaw ν (expMeasure 1) (expMeasure lamc)
  let θ := sharedShiftCriticalTilt d
  have hmass : exponentialIntensity L θ = 1 :=
    exponentialIntensity_sharedShiftLaw_criticalTilt ν hmean
  let _ : IsProbabilityMeasure (tiltedStepLaw L θ) :=
    isProbabilityMeasure_tiltedStepLaw_of_eq_one L hmass
  have hf : fieldLaw (chaseEscapeReproductionLaw ν lamc) = fieldLaw L := by
    simp only [fieldLaw, L, hL]
  rw [hf]
  exact CriticalKilled.ae_killedProgeny_ne_top L
    (sharedShiftCriticalTilt_pos hmean).le hmass 0
    (critical_firstNegative_ne_top_ae ν hmean le_rfl)

/-- Every vertex accepted by the survival gate is recovered at a sufficiently large
integer time, so it is counted by integer-time sampling. -/
private theorem mem_everInfected_iff (T : Tree) (c : Address → ℝ × ℝ) (u : Address) :
    u ∈ everInfected (couplingPath T 0 c) ↔ Present T u ∧ GapNonneg 0 c u := by
  classical
  by_cases hu : Present T u ∧ GapNonneg 0 c u
  · obtain ⟨n, hn⟩ := exists_nat_ge (recoveryWalk 0 c u)
    exact iff_of_true ⟨n, Or.inr (by simp [couplingPath, hu, hn])⟩ hu
  · simp [everInfected, couplingPath, hu]

/-- A coupling path with finitely many ever-infected vertices reaches a time without
infection, because each such vertex has a finite recovery time. -/
private theorem extinct_of_count_ne_top (T : Tree) (c : Address → ℝ × ℝ)
    (hfin : infectedCount (couplingPath T 0 c) ≠ ⊤) :
    ∃ n : ℕ, ∀ u : Address, couplingPath T 0 c n u ≠ .I := by
  classical
  have hS : (everInfected (couplingPath T 0 c)).Finite := Set.encard_ne_top_iff.mp hfin
  obtain ⟨r, hr⟩ := (hS.image (recoveryWalk 0 c)).bddAbove
  obtain ⟨n, hn⟩ := exists_nat_ge r
  refine ⟨n, fun u => ?_⟩
  by_cases hu : Present T u ∧ GapNonneg 0 c u
  · have hru : recoveryWalk 0 c u ≤ r :=
      hr ⟨u, (mem_everInfected_iff T c u).mpr hu, rfl⟩
    simp [couplingPath, hu, hru.trans hn]
  · simp [couplingPath, hu]

/-- The Proposition 3 extinction conclusion from Corollary 2 and Theorem 1. -/
theorem of_corollary_2
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : 1 < (offspringMean ν).toReal) (_hfin : offspringMean ν ≠ ⊤)
    (hc₂ : ∀ (ν : Measure ℕ) [IsProbabilityMeasure ν] (lam : ℝ) (_hlam : 0 < lam)
      (x : ℝ) (_hx : 0 ≤ x),
      (∀ (n : ℕ) (s : Set ℕ∞),
        ((bienaymeLaw ν).prod (clockLaw lam))
            {p | generationInfectedCount (couplingPath p.1 x p.2) n ∈ s} =
          fieldLaw (chaseEscapeReproductionLaw ν lam) {ω | survivorCount x ω n ∈ s}) ∧
      ∀ s : Set ℕ∞,
        ((bienaymeLaw ν).prod (clockLaw lam)) {p | infectedCount (couplingPath p.1 x p.2) ∈ s} =
          fieldLaw (chaseEscapeReproductionLaw ν lam) {ω | killedProgeny x ω ∈ s})
    (ht₁ : ∀ (T : Tree) (lam : ℝ) (_hlam : 0 < lam) (μ : Measure ChaseEscapePath)
      (_hμ : IsChaseEscapeLaw T lam {[]} μ),
      μ = (clockLaw lam).map (couplingPath T 0)) :
    ∀ᵐ T ∂bienaymeLaw ν, ∀ μ : Measure ChaseEscapePath,
      IsChaseEscapeLaw T (criticalRate (offspringMean ν).toReal) {[]} μ →
        ∀ᵐ X ∂μ, GetsExtinct X := by
  let lamc := criticalRate (offspringMean ν).toReal
  have hlamc : 0 < lamc := sharedShiftCriticalRate_pos hmean
  let _ : IsProbabilityMeasure (clockLaw lamc) := by
    unfold clockLaw chaseEscapeClockFieldLaw
    let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
    let _ : IsProbabilityMeasure (expMeasure lamc) := isProbabilityMeasure_expMeasure hlamc
    rw [dite_eq_left hlamc]
    infer_instance
  have hprod : ∀ᵐ p ∂(bienaymeLaw ν).prod (clockLaw lamc),
      infectedCount (couplingPath p.1 0 p.2) ≠ ⊤ := by
    rw [ae_iff]
    simpa using ((hc₂ ν lamc hlamc 0 le_rfl).2 {⊤}).trans
      (by simpa [ae_iff] using ae_killedProgeny ν hmean)
  filter_upwards [Measure.ae_ae_of_ae_prod hprod] with T hT
  intro μ hμ
  rw [ht₁ T lamc hlamc μ hμ]
  have hm := measurable_chaseEscapeClockPath T {[]} 0
  rw [Theorem1.clockPath_eq_couplingPath] at hm
  have hevent : MeasurableSet {X : ChaseEscapePath | ∃ n : ℕ, ∀ u : Address, X n u ≠ .I} := by
    simp only [Set.ofPred_exists, Set.ofPred_forall]
    exact MeasurableSet.iUnion fun n => MeasurableSet.iInter fun u =>
      (measurableSet_singleton ChaseEscapeStatus.I).compl.preimage (by fun_prop)
  exact ((ae_map_iff hm.aemeasurable hevent).mpr
    (hT.mono fun c hc => extinct_of_count_ne_top T c hc)).mono
    (fun _ ⟨n, hn⟩ => ⟨n, hn⟩)

end PredatorPreyTrees.Proposition3
