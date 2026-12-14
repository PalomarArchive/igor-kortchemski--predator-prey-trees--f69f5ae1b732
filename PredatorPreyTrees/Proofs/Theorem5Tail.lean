/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PredatorPreyTrees.Proofs.Theorem5Clock

/-! The boundary integral for the tail of the chase--escape count. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators

namespace PredatorPreyTrees.Theorem5

open BGW.LocallyFinite BGW.BranchingRandomWalk

/-- Average the tail of the gated branch count over the ancestral recovery vector. -/
def boundaryTail (d : ℕ) (A : Finset Address) (lam : ℝ) (hlam : 0 < lam) (n : ℕ) : ℝ :=
  letI : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  letI : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  ∫ R, (Measure.pi (fun _ : ↥(criticalDaryBoundary d A) =>
      (expMeasure lam).prod
        (fieldLaw (sharedShiftLaw (Measure.dirac d) (expMeasure 1) (expMeasure lam))))
    {z | (n : ℝ≥0∞) < (A.card : ℝ≥0∞) +
      ∑ i, if (z i).1 < R i then
        totalSurvivingProgeny (R i - (z i).1) (z i).2 else 0}).toReal
    ∂subcriticalDaryRecoveryVectorLaw d A

/-- A gate preserves joint measurability of a count in its starting point and field. -/
private theorem measurable_gated_joint {Ω : Type*} [MeasurableSpace Ω]
    {N : ℝ × Ω → ℝ≥0∞} (hN : Measurable N) :
    Measurable (fun p : ℝ × (ℝ × Ω) =>
      if p.2.1 < p.1 then N (p.1 - p.2.1, p.2.2) else 0) := by
  have hR : Measurable (fun p : ℝ × (ℝ × Ω) => p.1) := measurable_fst
  have he : Measurable (fun p : ℝ × (ℝ × Ω) => p.2.1) := measurable_fst.comp measurable_snd
  have hω : Measurable (fun p : ℝ × (ℝ × Ω) => p.2.2) := measurable_snd.comp measurable_snd
  exact Measurable.ite (measurableSet_lt he hR) (hN.comp ((hR.sub he).prodMk hω))
    measurable_const

/-- Joint measurability of a strictly gated progeny count in the recovery time, clock and field.
Copied from the private `RandomStartProgenyTail.measurable_gatedProgeny_joint`. -/
private theorem measurable_gatedProgeny_joint :
    Measurable (fun p : ℝ × (ℝ × ReproductionField) =>
      if p.2.1 < p.1 then totalSurvivingProgeny (p.1 - p.2.1) p.2.2 else 0) :=
  measurable_gated_joint measurable_totalSurvivingProgeny

/-- The gated branch count is measurable. -/
private theorem measurable_gatedCount {B : Type*} [Fintype B] (a : ℕ) :
    Measurable (fun p : (B → ℝ) × (B → ℝ × ReproductionField) =>
      (a : ℝ≥0∞) + ∑ i, if (p.2 i).1 < p.1 i then
        totalSurvivingProgeny (p.1 i - (p.2 i).1) (p.2 i).2 else 0) := by
  let X := (B → ℝ) × (B → ℝ × ReproductionField)
  have hg (i : B) : Measurable (fun p : X =>
      if (p.2 i).1 < p.1 i then
        totalSurvivingProgeny (p.1 i - (p.2 i).1) (p.2 i).2 else 0) := by
    have hi : Measurable (fun p : X => (p.1 i, p.2 i)) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
    exact measurable_gatedProgeny_joint.comp hi
  exact (Finset.measurable_fun_sum _ fun i _ => hg i).const_add _

/-- Under the product law, a branch infection clock almost surely differs from its recovery time. -/
private theorem ae_ne_recovery {B : Type*} [Fintype B] (ρ : Measure (B → ℝ))
    [IsProbabilityMeasure ρ] (L : Measure Reproduction) [IsProbabilityMeasure L]
    (lam : ℝ) (hlam : 0 < lam) :
    let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
    ∀ᵐ p ∂ρ.prod (Measure.pi fun _ : B => (expMeasure lam).prod (fieldLaw L)),
      ∀ b : B, (p.2 b).1 ≠ p.1 b := by
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  refine ae_all_iff.mpr fun b => ?_
  apply (Measure.ae_prod_iff_ae_ae (by measurability : MeasurableSet
    {p : (B → ℝ) × (B → ℝ × ReproductionField) | (p.2 b).1 ≠ p.1 b})).2
  filter_upwards [] with R
  let Q : Measure (B → ℝ × ReproductionField) :=
    Measure.pi fun _ : B => (expMeasure lam).prod (fieldLaw L)
  let f : (B → ℝ × ReproductionField) → ℝ := fun q => (q b).1
  have hf : Measurable f := (measurable_pi_apply b).fst
  have hmap : Q.map f = expMeasure lam := by
    change Q.map (Prod.fst ∘ fun q => q b) = _
    rw [← Measure.map_map measurable_fst (measurable_pi_apply b)]
    dsimp [Q]
    rw [Measure.pi_map_eval, Measure.map_smul, Measure.map_fst_prod]
    · simp
    · exact measurable_fst.aemeasurable
  change ∀ᵐ q ∂Q, f q ≠ R b
  apply (ae_map_iff hf.aemeasurable (by measurability : MeasurableSet {e : ℝ | e ≠ R b})).1
  rw [hmap, ae_iff]
  simp
  change (volume.withDensity (exponentialPDF lam)) {R b} = 0
  exact measure_singleton _

/-- The clock-path count and the gated branch integral give the same strict tail. -/
theorem infectedTail_eq_boundaryTail (d : ℕ) (A : Finset Address) (lam : ℝ) (hlam : 0 < lam)
    (hroot : [] ∈ A) (hp : ∀ u ∈ A, Present (daryTree d) u)
    (hconn : ∀ u ∈ A, u.dropLast ∈ A) (μ : Measure ChaseEscapePath)
    (hμ : IsChaseEscapeLaw (daryTree d) lam A μ) (n : ℕ) :
    infectedTail μ n = boundaryTail d A lam hlam n := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let B := ↥(criticalDaryBoundary d A)
  let ρ := subcriticalDaryRecoveryVectorLaw d A
  let L := sharedShiftLaw (Measure.dirac d) (expMeasure 1) (expMeasure lam)
  let Q := Measure.pi fun _ : B => (expMeasure lam).prod (fieldLaw L)
  let S : Set ((B → ℝ) × (B → ℝ × ReproductionField)) :=
    {p | (n : ℝ≥0∞) < (A.card : ℝ≥0∞) +
      ∑ i, if (p.2 i).1 < p.1 i then
        totalSurvivingProgeny (p.1 i - (p.2 i).1) (p.2 i).2 else 0}
  let _ : IsProbabilityMeasure ρ := by
    dsimp [ρ, subcriticalDaryRecoveryVectorLaw]
    infer_instance
  let _ : IsProbabilityMeasure L := by
    dsimp [L]
    infer_instance
  let _ : IsProbabilityMeasure Q := by
    dsimp only [Q]
    infer_instance
  have hS : MeasurableSet S := measurableSet_lt measurable_const (measurable_gatedCount A.card)
  have hdata := map_boundaryData d A lam hlam hconn
  change (chaseEscapeClockFieldLaw lam).map (boundaryData d A) = ρ.prod Q at hdata
  have htie :
      ∀ᵐ c ∂chaseEscapeClockFieldLaw lam,
        ∀ b : B, (c b.1).2 ≠ chaseEscapeBoundaryRecoveryTime b.1 (fun v => (c v).1) := by
    have hm : MeasurableSet {p : (B → ℝ) × (B → ℝ × ReproductionField) |
        ∀ b : B, (p.2 b).1 ≠ p.1 b} := by
      rw [show {p : (B → ℝ) × (B → ℝ × ReproductionField) |
          ∀ b : B, (p.2 b).1 ≠ p.1 b} = ⋂ b, {p | (p.2 b).1 ≠ p.1 b} by ext p; simp]
      exact MeasurableSet.iInter fun b => by measurability
    have he := (ae_map_iff (measurable_boundaryData d A).aemeasurable hm).1
      (hdata.symm ▸ ae_ne_recovery ρ L lam hlam)
    exact he
  have hvalid : IsChaseEscapeInitialConfiguration (daryTree d) A := ⟨hroot, hp, hconn⟩
  rw [infectedTail_eq,
    chaseEscapeRateLaw_unique _ _ _ hvalid ((isChaseEscapeLaw_iff _ _ _ _).mp hμ)
      (chaseEscapeClockPathLaw_rateLaw _ _ hlam _ hvalid)]
  unfold chaseEscapeFiniteSetCTMCTail chaseEscapeClockPathLaw
  rw [Measure.map_apply (measurable_chaseEscapeClockPath _ _ _)
    (measurableSet_lt measurable_const measurable_chaseEscapeEverInfectedCount)]
  have hevent : (chaseEscapeClockPath (daryTree d) A 0) ⁻¹'
      {X | (n : ℝ≥0∞) < chaseEscapeEverInfectedCount X} =ᵐ[chaseEscapeClockFieldLaw lam]
      (boundaryData d A) ⁻¹' S := by
    filter_upwards [htie] with c hc
    change ((n : ℝ≥0∞) < chaseEscapeEverInfectedCount
      (chaseEscapeClockPath (daryTree d) A 0 c)) = _
    rw [path_count d A hroot hp hconn]
    simp only [Set.mem_preimage, S, boundaryData]
    congr 2
    apply Finset.sum_congr rfl
    intro b _
    split_ifs with hb
    · rfl
    · exact totalSurvivingProgeny_eq_zero_of_neg
        (sub_neg.mpr (lt_of_le_of_ne (le_of_not_gt hb) (hc b).symm))
  rw [measure_congr hevent, ← Measure.map_apply (measurable_boundaryData d A) hS, hdata]
  change ((ρ.prod Q) S).toReal = ∫ R, (Q (Prod.mk R ⁻¹' S)).toReal ∂ρ
  rw [Measure.prod_apply hS]
  exact (integral_toReal (measurable_measure_prodMk_left hS).aemeasurable
    (Measure.ae_measure_lt_top (μ := ρ) hS (measure_ne_top (ρ.prod Q) S))).symm

end PredatorPreyTrees.Theorem5
