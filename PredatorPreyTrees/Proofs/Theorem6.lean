/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PredatorPreyTrees.RateLaw

/-!
# The coupling in Theorem 6

Replace the field's root timer by the independent starting timer. Identify the two
birth and removal times and match the ancestry tests by shifting the prefix length
by one. Check the replacement law on finite boxes by integrating the modified root
coordinate. Coordinatewise measurability and composition of pushforwards then give
the path law.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open BGW.LocallyFinite BGW.BranchingRandomWalk
open scoped BigOperators NNReal

namespace PredatorPreyTrees.Theorem6

/-- Use the independent starting timer at the root and retain every arrival clock. -/
private def replaceRootTimer (ω : BACouplingField) : BAField :=
  fun u => if u = [] then (ω.1, (ω.2 u).2) else ω.2 u

/-- Replacing the timer is measurable in the product measurable spaces. -/
private theorem measurable_replaceRootTimer : Measurable replaceRootTimer := by
  apply Measurable.of_eval
  intro u
  by_cases hu : u = []
  · simpa only [replaceRootTimer, ite_eq_left hu] using
      (measurable_fst.prodMk ((measurable_pi_apply u).comp measurable_snd).snd :
        Measurable (fun ω : BACouplingField => (ω.1, (ω.2 u).2)))
  · have h : Measurable (fun ω : BACouplingField => ω.2 u) :=
      (measurable_pi_apply u).comp measurable_snd
    simpa only [replaceRootTimer, ite_eq_right hu] using h

/-- The replacement leaves the sum of inter-arrival times along a label unchanged. -/
private theorem birthTime_replaceRootTimer (ω : BACouplingField) (u : Address) :
    birthTime (replaceRootTimer ω) u = walkB ω u := by
  unfold birthTime arrivalTime walkB
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  by_cases h : u.take i = [] <;> simp [replaceRootTimer, h]

/-- The root summand is the starting timer and the remaining summands are the increments of D. -/
private theorem removalTime_replaceRootTimer (ω : BACouplingField) (u : Address) :
    removalTime (replaceRootTimer ω) u = walkD ω u := by
  rw [removalTime, Finset.sum_range_succ', walkD]
  simp only [List.take_zero, replaceRootTimer]
  rw [add_comm ω.1]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hlen : (u.take (k + 1)).length = k + 1 :=
    List.length_take_of_le (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
  have hne : u.take (k + 1) ≠ [] := by
    intro he
    simp [he] at hlen
  rw [ite_eq_right hne]

/-- A nonempty prefix's walk test is precisely the birth comparison with its parent. -/
private theorem walkV'_take_succ_nonneg (ω : BACouplingField) (u : Address) {k : ℕ}
    (hk : k < u.length) :
    0 ≤ walkV' ω (u.take (k + 1)) ↔
      birthTime (replaceRootTimer ω) (u.take (k + 1)) ≤
        removalTime (replaceRootTimer ω) (u.take k) := by
  have hlen : (u.take (k + 1)).length = k + 1 :=
    List.length_take_of_le (Nat.succ_le_of_lt hk)
  have hne : u.take (k + 1) ≠ [] := by
    intro he
    simp [he] at hlen
  have hparent : (u.take (k + 1)).dropLast = u.take k := by
    rw [List.dropLast_eq_take, hlen, Nat.add_sub_cancel, List.take_take,
      Nat.min_eq_left (Nat.le_succ k)]
  rw [walkV', ite_eq_right hne, hparent, sub_nonneg, birthTime_replaceRootTimer,
    removalTime_replaceRootTimer]

/-- The empty prefix always passes the walk test, while each later prefix tests a birth. -/
private theorem isBorn_replaceRootTimer (ω : BACouplingField) (u : Address) :
    IsBorn (replaceRootTimer ω) u ↔
      IsLabel u ∧ ∀ k ∈ Finset.range (u.length + 1), 0 ≤ walkV' ω (u.take k) := by
  unfold IsBorn
  refine and_congr_right (fun _ => ⟨?_, ?_⟩)
  · intro h k hk
    cases k with
    | zero => simp [walkV', walkB]
    | succ k =>
      have hlt : k < u.length := Nat.lt_of_succ_lt_succ (Finset.mem_range.mp hk)
      exact (walkV'_take_succ_nonneg ω u hlt).2 (h k (Finset.mem_range.mpr hlt))
  · intro h k hk
    have hlt := Finset.mem_range.mp hk
    exact (walkV'_take_succ_nonneg ω u hlt).1
      (h (k + 1) (Finset.mem_range.mpr (Nat.succ_lt_succ hlt)))

/-- The two paths agree at every time and address after replacing the root timer. -/
private theorem baCouplingPath_eq : baCouplingPath = baPath ∘ replaceRootTimer := by
  funext ω t u
  by_cases hb : IsBorn (replaceRootTimer ω) u
  · have hc := (isBorn_replaceRootTimer ω u).1 hb
    simp only [Function.comp_apply, baCouplingPath, baPath, ite_eq_left hc, ite_eq_left hb,
      birthTime_replaceRootTimer, removalTime_replaceRootTimer]
  · have hc := mt (isBorn_replaceRootTimer ω u).2 hb
    simp only [Function.comp_apply, baCouplingPath, baPath, ite_eq_right hc, ite_eq_right hb]

/-- An arrival time is a finite sum of measurable clock coordinates. -/
private theorem measurable_arrivalTime (u : Address) (k : ℕ) :
    Measurable (fun ω : BAField => arrivalTime ω u k) := by
  unfold arrivalTime
  exact Finset.measurable_sum _ fun i _ =>
    (measurable_pi_apply i).comp (measurable_pi_apply u).snd

/-- The birth time is measurable for each fixed label. -/
private theorem measurable_birthTime (u : Address) :
    Measurable (fun ω : BAField => birthTime ω u) := by
  unfold birthTime
  exact Finset.measurable_sum _ fun i _ => measurable_arrivalTime (u.take i) (u.getD i 0)

/-- The removal time is measurable for each fixed label. -/
private theorem measurable_removalTime (u : Address) :
    Measurable (fun ω : BAField => removalTime ω u) := by
  unfold removalTime
  exact Finset.measurable_sum _ fun k _ => (measurable_pi_apply (u.take k)).fst

/-- Being born is a measurable event for each fixed label. -/
private theorem measurableSet_isBorn (u : Address) : MeasurableSet {ω | IsBorn ω u} := by
  classical
  by_cases hu : IsLabel u
  · have heq : {ω | IsBorn ω u} =
        ⋂ k ∈ Finset.range u.length,
          {ω | birthTime ω (u.take (k + 1)) ≤ removalTime ω (u.take k)} := by
      ext ω
      simp [IsBorn, hu]
    rw [heq]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_le (measurable_birthTime _) (measurable_removalTime _)
  · have heq : {ω | IsBorn ω u} = ∅ := by
      ext ω
      simp [IsBorn, hu]
    rw [heq]
    exact MeasurableSet.empty

/-- The birth-and-assassination path is measurable at every time and label. -/
private theorem measurable_baPath : Measurable baPath := by
  apply Measurable.of_eval
  intro t
  apply Measurable.of_eval
  intro u
  unfold baPath
  exact Measurable.ite (measurableSet_isBorn u)
    (Measurable.ite (measurableSet_le (measurable_removalTime u) measurable_const)
      measurable_const
      (Measurable.ite (measurableSet_le (measurable_birthTime u) measurable_const)
        measurable_const measurable_const))
    measurable_const

/-- Integrating the replaced root coordinate gives the original field law on measurable boxes. -/
private theorem map_replaceRootTimer (κ : Measure ℝ) [IsProbabilityMeasure κ]
    (lam : ℝ) (hlam : 0 < lam) :
    (baCouplingLaw κ lam).map replaceRootTimer = baFieldLaw κ lam := by
  classical
  let : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let η : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => expMeasure lam)
  let ν : Measure (ℝ × (ℕ → ℝ)) := κ.prod η
  let : IsProbabilityMeasure η := by dsimp [η]; infer_instance
  let : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  change (κ.prod (Measure.infinitePi (fun _ : Address => ν))).map replaceRootTimer =
    Measure.infinitePi (fun _ : Address => ν)
  apply Measure.eq_infinitePi
  intro s t ht
  have htbox : MeasurableSet ((s : Set Address).pi t) :=
    MeasurableSet.pi s.countable_toSet fun u _ => ht u
  rw [Measure.map_apply measurable_replaceRootTimer htbox,
    Measure.prod_apply (measurable_replaceRootTimer htbox)]
  let sectionBox (r : ℝ) (u : Address) : Set (ℝ × (ℕ → ℝ)) :=
    if u = [] then (fun a : ℝ × (ℕ → ℝ) => (r, a.2)) ⁻¹' t u else t u
  have hsection (r : ℝ) :
      Prod.mk r ⁻¹' (replaceRootTimer ⁻¹' (s : Set Address).pi t) =
        (s : Set Address).pi (sectionBox r) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi]
    apply forall_congr'
    intro u
    by_cases hu : u = []
    · subst u
      simp [sectionBox, replaceRootTimer]
    · simp [sectionBox, replaceRootTimer, hu]
  have hmeas (r : ℝ) (u : Address) : MeasurableSet (sectionBox r u) := by
    by_cases hu : u = []
    · simpa only [sectionBox, ite_eq_left hu] using
        (measurable_const.prodMk measurable_snd) (ht u)
    · simpa only [sectionBox, ite_eq_right hu] using ht u
  simp_rw [hsection, Measure.infinitePi_pi _ (fun u _ => hmeas _ u)]
  by_cases hs : ([] : Address) ∈ s
  · have hroot (r : ℝ) : ν (sectionBox r []) = η (Prod.mk r ⁻¹' t []) := by
      change ν (Prod.snd ⁻¹' (Prod.mk r ⁻¹' t [])) = _
      rw [← Measure.map_apply measurable_snd (measurable_prodMk_left (ht []))]
      simp [ν]
    have hprod (r : ℝ) :
        (∏ u ∈ s, ν (sectionBox r u)) =
          η (Prod.mk r ⁻¹' t []) * ∏ u ∈ s.erase [], ν (t u) := by
      rw [← Finset.mul_prod_erase s (fun u => ν (sectionBox r u)) hs, hroot]
      congr 1
      exact Finset.prod_congr rfl fun u hu => by
        simp [sectionBox, (Finset.mem_erase.mp hu).1]
    simp_rw [hprod]
    rw [lintegral_mul_const _ (measurable_measure_prodMk_left (ht [])),
      ← Measure.prod_apply (ht [])]
    exact (Finset.mul_prod_erase s (fun u => ν (t u)) hs)
  · have hprod (r : ℝ) : (∏ u ∈ s, ν (sectionBox r u)) = ∏ u ∈ s, ν (t u) := by
      apply Finset.prod_congr rfl
      intro u hu
      have hne : u ≠ [] := fun h => hs (h ▸ hu)
      simp [sectionBox, hne]
    simp [hprod]

/-- The path laws in Theorem 6 coincide on every measurable set. The pointwise identity
and the replacement law hold for every timer probability measure. -/
theorem pathLaw (κ : Measure ℝ) [IsProbabilityMeasure κ] (_hκ : κ (Set.Iic 0) = 0)
    (lam : ℝ) (hlam : 0 < lam)
    (S : Set ChaseEscapePath) (hS : MeasurableSet S) :
    baFieldLaw κ lam (baPath ⁻¹' S) = baCouplingLaw κ lam (baCouplingPath ⁻¹' S) := by
  have hcoupling : Measurable baCouplingPath := by
    rw [baCouplingPath_eq]
    exact measurable_baPath.comp measurable_replaceRootTimer
  rw [← Measure.map_apply measurable_baPath hS, ← Measure.map_apply hcoupling hS,
    baCouplingPath_eq, ← Measure.map_map measurable_baPath measurable_replaceRootTimer,
    map_replaceRootTimer κ lam hlam]

end PredatorPreyTrees.Theorem6
