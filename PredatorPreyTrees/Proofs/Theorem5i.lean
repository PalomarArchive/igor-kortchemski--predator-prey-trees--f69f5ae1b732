/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PredatorPreyTrees.Proofs.Theorem5Tail
public import BGW.BranchingRandomWalk.CriticalDaryAHZ
public import BGW.BranchingRandomWalk.CriticalDaryAHZAuxTail
public import BGW.BranchingRandomWalk.CriticalDaryAHZAuxWeights
public import PredatorPreyTrees.Proofs.Theorem9i

/-!
# Theorem 5 (i)

* Identify the external boundary with the children that first leave the initial set.
* Split the clock-path infected set into the initial set and killed progenies below that
  boundary. Extract the joint ancestral recovery vector and the independent branch clocks.
* Apply the critical recovery-integral limit and convert it to the asymptotic equivalence
  in the statement.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Asymptotics
open scoped ENNReal BigOperators Topology

namespace PredatorPreyTrees.Theorem5

open BGW.LocallyFinite BGW.BranchingRandomWalk

/-- Boundary recovery times are measurable functions of the recovery clocks. -/
private theorem measurable_recoveryVector (d : ℕ) (A : Finset Address) :
    Measurable (fun (c : Address → ℝ) (u : ↥(criticalDaryBoundary d A)) =>
      chaseEscapeBoundaryRecoveryTime u.1 c) :=
  Measurable.of_eval fun u => measurable_chaseEscapeBoundaryRecoveryTime u.1

/-- Each coordinate of the d-ary boundary recovery vector is Gamma with shape its depth and
rate one. -/
private theorem recoveryVector_eval (d : ℕ) (A : Finset Address)
    (u : ↥(criticalDaryBoundary d A)) :
    (subcriticalDaryRecoveryVectorLaw d A).map (fun R => R u) =
      gammaMeasure (u.1.length : ℝ) 1 := by
  unfold subcriticalDaryRecoveryVectorLaw
  rw [Measure.map_map (measurable_pi_apply u) (measurable_recoveryVector d A)]
  exact chaseEscapeRecoveryClockLaw_map_boundaryRecoveryTime
    (boundary_length_pos u.2)

/-- The d-ary boundary recovery coordinates are almost surely nonnegative. -/
private theorem recoveryVector_support (d : ℕ) (A : Finset Address) :
    ∀ᵐ R ∂subcriticalDaryRecoveryVectorLaw d A, ∀ i, 0 ≤ R i := by
  unfold subcriticalDaryRecoveryVectorLaw
  have hset : MeasurableSet {R : ↥(criticalDaryBoundary d A) → ℝ | ∀ i, 0 ≤ R i} := by
    rw [show {R : ↥(criticalDaryBoundary d A) → ℝ | ∀ i, 0 ≤ R i} =
      ⋂ i, {R | 0 ≤ R i} by ext R; simp]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
  apply (ae_map_iff (measurable_recoveryVector d A).aemeasurable hset).2
  filter_upwards [CriticalDaryAHZAux.recoveryClockLaw_ae_nonneg] with c hc
  intro u
  show 0 ≤ chaseEscapeBoundaryRecoveryTime u.1 c
  exact Finset.sum_nonneg fun k _ => hc _

/-- The majorant `(x + 1) e^{ρ⋆ x}`, at the nonnegative parts of the recovery coordinates, is
integrable under the d-ary boundary recovery law because `ρ⋆ < 1`. -/
private theorem recoveryVector_majorant (d : ℕ) (hd : 2 ≤ d)
    (A : Finset Address) :
    Integrable (fun R => ∑ i, (max (R i) 0 + 1) *
      Real.exp (sharedShiftCriticalTilt d * max (R i) 0))
      (subcriticalDaryRecoveryVectorLaw d A) := by
  have hρ := CriticalDaryAHZAux.criticalDary_tilt_lt_one d hd
  apply integrable_finsetSum
  intro u _
  have hk : ((u.1.length : ℕ) : ℝ) = ((u.1.length - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub (boundary_length_pos u.2), Nat.cast_one]
    ring
  have hgamma : Integrable (fun R : ℝ => (max R 0 + 1) *
      Real.exp (sharedShiftCriticalTilt d * max R 0))
      ((subcriticalDaryRecoveryVectorLaw d A).map (fun R => R u)) := by
    rw [recoveryVector_eval d A u, hk]
    exact CriticalDaryAHZAux.integrable_gamma_max_add_one_exp _ hρ
  exact hgamma.comp_measurable (measurable_pi_apply u)

/-- The critical normalized tail of the boundary product, integrated over recovery. -/
private theorem tendsto_critical_boundary (d : ℕ) (hd : 2 ≤ d) (A : Finset Address) :
    Tendsto (fun n : ℕ => (n * Real.log n ^ 2) *
      boundaryTail d A (sharedShiftCriticalRate d) (CriticalDaryAHZAux.criticalDary_rate_pos d hd) n)
      atTop (𝓝 (criticalDaryBoundaryWeight d A)) := by
  let _ : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate d)) :=
    isProbabilityMeasure_expMeasure (CriticalDaryAHZAux.criticalDary_rate_pos d hd)
  let _ : IsProbabilityMeasure (subcriticalDaryRecoveryVectorLaw d A) := by
    unfold subcriticalDaryRecoveryVectorLaw
    infer_instance
  have hρ := CriticalDaryAHZAux.criticalDary_tilt_lt_one d hd
  have hlim := CriticalDaryAHZAux.tendsto_criticalDary_boundaryRecovery_mul d hd
    (fun _ hx => ahzCriticalDaryFixedStartTail d hd hx)
    (subcriticalDaryRecoveryVectorLaw d A) A.card
    (recoveryVector_support d A) (recoveryVector_majorant d hd A)
  change Tendsto (fun n : ℕ => (n * Real.log n ^ 2) *
      boundaryTail d A (sharedShiftCriticalRate d) (CriticalDaryAHZAux.criticalDary_rate_pos d hd) n)
      atTop (𝓝 (∫ R, ∑ i, criticalDaryRandomStartWeight d (R i)
        ∂subcriticalDaryRecoveryVectorLaw d A)) at hlim
  have hlen (u : ↥(criticalDaryBoundary d A)) : 0 < u.1.length :=
    boundary_length_pos u.2
  have hk (u : ↥(criticalDaryBoundary d A)) :
      ((u.1.length : ℕ) : ℝ) = ((u.1.length - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub (hlen u), Nat.cast_one]
    ring
  have hW : criticalDaryRandomStartWeight d = fun R =>
      ((1 + Real.sqrt ((d : ℝ) / ((d : ℝ) - 1))) * sharedShiftCriticalRate d) *
        (if 0 ≤ R then R * Real.exp (sharedShiftCriticalTilt d * R) else 0) := by
    funext R
    rw [criticalDaryRandomStartWeight_eq d hd R]
    by_cases hR : 0 ≤ R
    · rw [max_eq_left hR, ite_eq_left hR]
      ring
    · rw [max_eq_right (le_of_not_ge hR), ite_eq_right hR]
      ring
  have hW' : criticalDaryRandomStartWeight d = fun R =>
      (1 + Real.sqrt ((d : ℝ) / ((d : ℝ) - 1))) * sharedShiftCriticalRate d * max R 0 *
        Real.exp (sharedShiftCriticalTilt d * R) :=
    funext (criticalDaryRandomStartWeight_eq d hd)
  have hmeasW : Measurable (criticalDaryRandomStartWeight d) := by
    rw [hW']
    exact ((continuous_const.mul (continuous_id.max continuous_const)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).measurable
  have hweight (u : ↥(criticalDaryBoundary d A)) :
      Integrable (fun R => criticalDaryRandomStartWeight d (R u))
        (subcriticalDaryRecoveryVectorLaw d A) := by
    have hgamma : Integrable (criticalDaryRandomStartWeight d)
        ((subcriticalDaryRecoveryVectorLaw d A).map (fun R => R u)) := by
      rw [recoveryVector_eval d A u, hk u, hW]
      exact (CriticalDaryAHZAux.integrable_gamma_first_exp _ hρ).const_mul _
    exact hgamma.comp_measurable (measurable_pi_apply u)
  have heval (u : ↥(criticalDaryBoundary d A)) :
      (∫ R, criticalDaryRandomStartWeight d (R u) ∂subcriticalDaryRecoveryVectorLaw d A) =
        criticalDaryBoundaryStartWeight d (u.1.length - 1) := by
    unfold criticalDaryBoundaryStartWeight
    rw [← integral_map (measurable_pi_apply u).aemeasurable hmeasW.aestronglyMeasurable,
      recoveryVector_eval d A u, hk u]
  have hcoef : (∫ R, ∑ i, criticalDaryRandomStartWeight d (R i)
      ∂subcriticalDaryRecoveryVectorLaw d A) = criticalDaryBoundaryWeight d A := by
    rw [integral_finsetSum Finset.univ (fun u _ => hweight u)]
    simp_rw [heval, criticalDaryBoundaryStartWeight_eq d hd]
    rw [criticalDaryBoundaryWeight, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    rw [Nat.cast_sub (hlen u), Nat.cast_one]
    ring
  rw [hcoef] at hlim
  exact hlim

/-- The boundary of a finite initial set containing the root is nonempty for positive degree. -/
theorem boundary_nonempty (d : ℕ) (hd : 1 ≤ d) (A : Finset Address) (hroot : [] ∈ A) :
    (criticalDaryBoundary d A).Nonempty := by
  classical
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image A List.length ⟨[], hroot⟩
  have hnot : a ++ [1] ∉ A := by
    intro hmem
    have := hmax (a ++ [1]) hmem
    simp at this
  exact ⟨a ++ [1], mem_boundary.mpr ⟨hnot, a, ha, 1, Finset.mem_Icc.mpr ⟨le_rfl, hd⟩, rfl⟩⟩

/-- The critical boundary coefficient is strictly positive on the source domain. -/
private theorem criticalBoundaryWeight_pos (d : ℕ) (hd : 2 ≤ d) (A : Finset Address)
    (hroot : [] ∈ A) : 0 < criticalDaryBoundaryWeight d A := by
  classical
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hbase : 0 < (d : ℝ) - Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) := by
    apply sub_pos.mpr
    rw [Real.sqrt_lt' (by linarith : 0 < (d : ℝ))]
    nlinarith
  obtain ⟨u, hu⟩ := boundary_nonempty d (by omega) A hroot
  let _ : Nonempty ↥(criticalDaryBoundary d A) := ⟨⟨u, hu⟩⟩
  unfold criticalDaryBoundaryWeight
  apply mul_pos (by positivity)
  apply Finset.sum_pos
  · intro b _
    have hb : (0 : ℝ) < b.1.length := by exact_mod_cast boundary_length_pos b.2
    exact div_pos hb (by positivity)
  · exact Finset.univ_nonempty

/-- A sum over the library boundary is the finsum over the project's boundary. -/
theorem sum_boundary_eq_finsum (d : ℕ) (A : Finset Address)
    (hpresent : ∀ u ∈ A, Present (daryTree d) u) (hconn : ∀ u ∈ A, u.dropLast ∈ A)
    (f : Address → ℝ) :
    (∑ u : ↥(criticalDaryBoundary d A), f u.1) = ∑ᶠ u ∈ outerBoundary (daryTree d) A, f u := by
  rw [boundary_eq d A hpresent hconn,
    finsum_mem_eq_finite_toFinset_sum _ (Finset.finite_toSet _), Finset.finite_toSet_toFinset]
  exact Finset.sum_coe_sort _ f

/-- The critical library coefficient is the sum over the project's external boundary. -/
private theorem criticalBoundaryWeight_eq (d : ℕ) (A : Finset Address)
    (hpresent : ∀ u ∈ A, Present (daryTree d) u) (hconn : ∀ u ∈ A, u.dropLast ∈ A) :
    criticalDaryBoundaryWeight d A =
      (1 + Real.sqrt (d / (d - 1))) *
        (∑ᶠ u ∈ outerBoundary (daryTree d) A,
          (u.length : ℝ) / (d * (d - Real.sqrt (d * (d - 1))) ^ (u.length - 1))) := by
  unfold criticalDaryBoundaryWeight
  exact congrArg (_ * ·) (sum_boundary_eq_finsum d A hpresent hconn
    (fun u => (u.length : ℝ) / (d * (d - Real.sqrt (d * (d - 1))) ^ (u.length - 1))))

/-- Theorem 5 (i) for any law satisfying the finite-subtree rate specification. -/
theorem theorem_5_i_proof (d : ℕ) (hd : 2 ≤ d) (A : Finset Address) (hroot : [] ∈ A)
    (hpresent : ∀ u ∈ A, Present (daryTree d) u) (hconn : ∀ u ∈ A, u.dropLast ∈ A)
    (μ : Measure ChaseEscapePath) (hμ : IsChaseEscapeLaw (daryTree d) (criticalRate d) A μ) :
    (fun n : ℕ => infectedTail μ n) ~[atTop]
      fun n : ℕ => (1 + Real.sqrt (d / (d - 1))) *
        (∑ᶠ u ∈ outerBoundary (daryTree d) A,
          (u.length : ℝ) / (d * (d - Real.sqrt (d * (d - 1))) ^ (u.length - 1))) *
        (1 / (n * Real.log n ^ 2)) := by
  rw [Theorem9.criticalRate_eq] at hμ
  have hlim := tendsto_critical_boundary d hd A
  simp_rw [← infectedTail_eq_boundaryTail d A _ _ hroot hpresent hconn μ hμ] at hlim
  have h := Theorem9.isEquivalent_mul_inv_of_tendsto
    (fun n => infectedTail μ n) (fun n => n * Real.log n ^ 2) _
    (criticalBoundaryWeight_pos d hd A hroot).ne' Theorem9.tendsto_nat_mul_log_sq hlim
  simpa only [criticalBoundaryWeight_eq d A hpresent hconn, one_div] using h

end PredatorPreyTrees.Theorem5
