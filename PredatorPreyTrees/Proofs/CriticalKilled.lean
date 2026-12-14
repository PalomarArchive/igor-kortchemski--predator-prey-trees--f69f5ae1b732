/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PredatorPreyTrees.Defs
public import BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAux

/-!
Use a common generation criterion for extinction: a prefix-closed survivor set with finite
levels is almost surely finite if the expected level sizes tend to zero.

For Proposition 3, killed many-to-one bounds the expected level sizes by survival probabilities
of the tilted walk. Transfer finiteness through Corollary 2, then condition on the Galton–Watson
tree and apply Theorem 1.

For Theorem 8, the expected exponential weight lost to killing per surviving parent is at least
the clock rate divided by the tilt. Bound the total expected count by telescoping this loss.
The argument uses the attained exponential moment and applies at an endpoint minimizer.
Transfer finiteness through Corollary 7.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace PredatorPreyTrees.CriticalKilled

open BGW.LocallyFinite BGW.BranchingRandomWalk

/-- The cardinality of one level, allowing countably many children. -/
def levelCount (S : Set Address) (n : ℕ) : ℝ≥0∞ :=
  ({u ∈ S | u.length = n}.encard : ℝ≥0∞)

/-- A finite-level prefix-closed set is almost surely finite when the expected sizes of
its levels tend to zero. -/
theorem ae_finite_of_tendsto_levelCount {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Ω → Set Address)
    (hprefix : ∀ ω u, u ∈ S ω → ∀ k ≤ u.length, u.take k ∈ S ω)
    (hm : ∀ n, Measurable (fun ω => levelCount (S ω) n))
    (hlevel : ∀ᵐ ω ∂P, ∀ n, {u ∈ S ω | u.length = n}.Finite)
    (hlim : Tendsto (fun n => ∫⁻ ω, levelCount (S ω) n ∂P) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, (S ω).Finite := by
  let A (ω : Ω) := (S ω).Infinite ∧ ∀ n, {u ∈ S ω | u.length = n}.Finite
  have ha (n : ℕ) : {ω | A ω} ⊆ {ω | 1 ≤ levelCount (S ω) n} := by
    intro ω hω
    have hu : ∃ u ∈ S ω, n ≤ u.length := by
      by_contra hn
      push Not at hn
      apply hω.1
      have hf : (⋃ k ∈ (↑(Finset.range n) : Set ℕ), {u ∈ S ω | u.length = k}).Finite :=
        (Finset.range n).finite_toSet.biUnion fun k _ => hω.2 k
      refine hf.subset ?_
      intro u hu
      exact Set.mem_iUnion₂.mpr ⟨u.length, Finset.mem_range.mpr (hn u hu), hu, rfl⟩
    obtain ⟨u, hu, hn⟩ := hu
    change 1 ≤ levelCount (S ω) n
    have hh : (1 : ℕ∞) ≤ {v ∈ S ω | v.length = n}.encard :=
      Set.one_le_encard_iff_nonempty.mpr ⟨u.take n, hprefix ω u hu n hn, List.length_take_of_le hn⟩
    simpa only [ENat.toENNReal_one, levelCount] using ENat.toENNReal_mono hh
  have hzero : P {ω | A ω} = 0 := by
    apply nonpos_iff_eq_zero.mp
    refine ge_of_tendsto' hlim (fun n => (measure_mono (ha n)).trans ?_)
    simpa using mul_meas_ge_le_lintegral₀ (hm n).aemeasurable (1 : ℝ≥0∞)
  have he : ∀ᵐ ω ∂P, ¬A ω := by simpa only [ae_iff, not_not] using hzero
  filter_upwards [he, hlevel] with ω he hl
  exact not_not.mp fun hf => he ⟨hf, hl⟩

/-- A prefix-closed set with summable expected level sizes is almost surely finite. -/
theorem ae_finite_of_summable_levelCount {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Ω → Set Address)
    (hprefix : ∀ ω u, u ∈ S ω → ∀ k ≤ u.length, u.take k ∈ S ω)
    (hm : ∀ n, Measurable (fun ω => levelCount (S ω) n))
    (hfin : (∑' n, ∫⁻ ω, levelCount (S ω) n ∂P) ≠ ⊤) :
    ∀ᵐ ω ∂P, (S ω).Finite := by
  refine ae_finite_of_tendsto_levelCount P S hprefix hm (ae_all_iff.mpr fun n => ?_)
    (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hfin)
  filter_upwards [ae_lt_top (hm n) (ENNReal.ne_top_of_tsum_ne_top hfin n)] with ω hω
  apply Set.encard_ne_top_iff.mp
  intro he
  exact hω.ne (by simp [levelCount, he])

/-- An initial segment of an existing address is present. -/
private theorem present_take {T : Tree} {u : Address} (hu : Present T u) (k : ℕ) :
    Present T (u.take k) := by
  induction u generalizing T k with
  | nil => simp
  | cons j u ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [List.take_succ_cons, present_cons]
      exact ⟨hu.1, hu.2.1, ih hu.2.2 k⟩

/-- The project's survivor set by generation agrees with the library's enumeration. -/
private theorem survivors_level_eq (x : ℝ) (ω : ReproductionField) (n : ℕ) :
    {u ∈ survivors x ω | u.length = n} = (survivingGeneration x ω n : Set Address) := by
  ext u
  rw [Finset.mem_coe, mem_survivingGeneration, mem_generation]
  constructor
  · intro hu
    exact ⟨⟨hu.1.1, hu.2⟩, fun k => hu.1.2 k (Finset.mem_range.mpr k.isLt)⟩
  · intro hu
    exact ⟨⟨hu.1.1, fun k hk => hu.2 ⟨k, Finset.mem_range.mp hk⟩⟩, hu.1.2⟩

/-- A unit exponential tilt whose walk exits below zero gives finite killed progeny. -/
theorem ae_killedProgeny_ne_top (L : Measure Reproduction) [IsProbabilityMeasure L]
    {θ : ℝ} (hθ : 0 ≤ θ) (hmass : exponentialIntensity L θ = 1)
    [IsProbabilityMeasure (tiltedStepLaw L θ)] (x : ℝ)
    (hexit : ∀ᵐ ξ ∂Measure.infinitePi (fun _ : ℕ => tiltedStepLaw L θ),
      firstNegative (walkPositions x ξ) ≠ ⊤) :
    ∀ᵐ ω ∂fieldLaw L, killedProgeny x ω ≠ ⊤ := by
  have hcount (n : ℕ) (ω : ReproductionField) :
      levelCount (survivors x ω) n = (survivingGeneration x ω n).card := by
    simp [levelCount, survivors_level_eq]
  have hm (n : ℕ) : Measurable (fun ω => levelCount (survivors x ω) n) := by
    simp_rw [hcount]
    exact (measurable_of_countable fun k : ℕ => (k : ℝ≥0∞)).comp
      (measurable_card_survivingGeneration x n)
  have hlim := CriticalDaryProgenyEstimatesAux.tendsto_lintegral_card_survivingGeneration
    L hθ hmass hexit
  have hf := ae_finite_of_tendsto_levelCount (fieldLaw L) (survivors x) ?_ hm
    (Eventually.of_forall fun ω n => by
      rw [survivors_level_eq]
      exact (survivingGeneration x ω n).finite_toSet)
    (by simpa only [hcount] using hlim)
  · exact hf.mono fun _ h => Set.encard_ne_top_iff.mpr h
  · intro ω u hu k hk
    refine ⟨present_take hu.1 k, fun j hj => ?_⟩
    have hjk : j ≤ k := by simpa [List.length_take_of_le hk] using hj
    rw [List.take_take, min_eq_left hjk]
    exact hu.2 j (Finset.mem_range.mpr (Nat.lt_succ_of_le (hjk.trans hk)))

end PredatorPreyTrees.CriticalKilled
