/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PredatorPreyTrees.Proofs.Theorem5i
public import PredatorPreyTrees.Proofs.Theorem9ii
public import BGW.BranchingRandomWalk.SubcriticalChaseEscape

/-! The subcritical limit and identification of the root constant in Theorem 5 (ii). -/

@[expose] public section

open Filter MeasureTheory Asymptotics
open scoped ENNReal BigOperators Topology

namespace PredatorPreyTrees.Theorem5

open BGW.LocallyFinite BGW.BranchingRandomWalk

/-- On the subcritical domain both roots are positive and strictly ordered. -/
private theorem roots_pos_lt (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) :
    0 < rhoMinus d lam ∧ rhoMinus d lam < rhoPlus d lam := by
  have hdR : 1 < ((d : ℝ≥0∞).toReal) := by
    simp only [ENNReal.toReal_natCast]
    exact_mod_cast (show 1 < d by omega)
  rw [Theorem9.rhoMinus_eq, Theorem9.rhoPlus_eq]
  exact ⟨sharedShiftRhoMinus_pos hdR hlam hsub,
    sharedShiftRhoMinus_lt_sharedShiftRhoPlus hdR hlam hsub⟩

/-- The subcritical exponent in the statement is the ratio of the two roots. -/
private theorem subcriticalExponent_eq (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) :
    subcriticalExponent d lam = sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam := by
  obtain ⟨hm, hmp⟩ := roots_pos_lt d hd lam hlam hsub
  have hp := hm.trans hmp
  have hsqrt : 0 < Real.sqrt (discriminant d lam) := by
    unfold rhoMinus rhoPlus at hmp
    linarith
  have hsq := Real.sq_sqrt (Real.sqrt_pos.mp hsqrt).le
  have hprod : rhoPlus d lam * rhoMinus d lam = ((d : ℝ) - 1) * lam := by
    unfold rhoPlus rhoMinus
    unfold discriminant at hsq ⊢
    linear_combination (-1 / 4 : ℝ) * hsq
  rw [← Theorem9.rhoPlus_eq, ← Theorem9.rhoMinus_eq, subcriticalExponent,
    show 1 - lam + Real.sqrt (discriminant d lam) = 2 * rhoPlus d lam by unfold rhoPlus; ring,
    mul_assoc, ← hprod]
  field_simp [hm.ne', hp.ne']
  ring

/-- The subcritical analytical tail is the boundary integral for the rate-law process. -/
private theorem subcriticalTail_eq (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) (A : Finset Address) (hroot : [] ∈ A)
    (hpresent : ∀ u ∈ A, Present (daryTree d) u) (hconn : ∀ u ∈ A, u.dropLast ∈ A)
    (μ : Measure ChaseEscapePath) (hμ : IsChaseEscapeLaw (daryTree d) lam A μ) (n : ℕ) :
    subcriticalDaryConnectedFiniteSetTail d hd lam hlam hsub A n = infectedTail μ n :=
  (infectedTail_eq_boundaryTail d A lam hlam hroot hpresent hconn μ hμ n).symm

/-- The frozen root asymptotic identifies its coefficient with the library's root constant. -/
private theorem rootConstant_eq (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) (C₁ : ℝ)
    (hC₁ : ∀ μ : Measure ChaseEscapePath, IsChaseEscapeLaw (daryTree d) lam {[]} μ →
      (fun n : ℕ => infectedTail μ n) ~[atTop]
        fun n : ℕ => C₁ * (n : ℝ) ^ (-subcriticalExponent d lam)) :
    subcriticalRootConstant d hd lam hlam hsub = C₁ := by
  have hroot : [] ∈ ({[]} : Finset Address) := by simp
  have hpresent : ∀ u ∈ ({[]} : Finset Address), Present (daryTree d) u := by simp
  have hconn : ∀ u ∈ ({[]} : Finset Address), u.dropLast ∈ ({[]} : Finset Address) := by simp
  obtain ⟨μ, hμ⟩ := chaseEscapeRateLaw_exists (daryTree d) lam hlam {[]}
    ⟨hroot, hpresent, hconn⟩
  have hμ' := (isChaseEscapeLaw_iff (daryTree d) lam {[]} μ).mpr hμ
  have hlim := tendsto_subcriticalDaryConnectedFiniteSetTail_root d hd lam hlam hsub
  simp_rw [subcriticalTail_eq d hd lam hlam hsub {[]} hroot hpresent hconn μ hμ',
    ← subcriticalExponent_eq d hd lam hlam hsub] at hlim
  have hpow : (fun n : ℕ => (n : ℝ) ^ subcriticalExponent d lam) ~[atTop]
      (fun n : ℕ => (n : ℝ) ^ subcriticalExponent d lam) := IsEquivalent.refl
  have hscaled := hpow.mul (hC₁ μ hμ')
  have hlim' : Tendsto (fun n : ℕ => (n : ℝ) ^ subcriticalExponent d lam * infectedTail μ n)
      atTop (𝓝 C₁) := by
    apply IsEquivalent.tendsto_const
    apply hscaled.congr_right
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [Pi.mul_apply, Function.const_apply, Real.rpow_neg hnR.le]
    rw [mul_left_comm, mul_inv_cancel₀ (Real.rpow_pos_of_pos hnR _).ne', mul_one]
  exact tendsto_nhds_unique hlim hlim'

/-- The subcritical boundary coefficient is the sum of the root-scaled clock weights. -/
private theorem subcriticalBoundaryWeight_eq (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) (A : Finset Address)
    (hpresent : ∀ u ∈ A, Present (daryTree d) u) (hconn : ∀ u ∈ A, u.dropLast ∈ A) :
    (∑ u : ↥(criticalDaryBoundary d A),
      subcriticalDaryBoundaryStartWeight d hd lam hlam hsub (u.1.length - 1)) =
      subcriticalRootConstant d hd lam hlam hsub * (lam / Real.sqrt (discriminant d lam)) *
        (∑ᶠ u ∈ outerBoundary (daryTree d) A,
          (((rhoMinus d lam + lam) ^ u.length)⁻¹ - ((rhoPlus d lam + lam) ^ u.length)⁻¹)) := by
  rw [← sum_boundary_eq_finsum d A hpresent hconn, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  have hlen : u.1.length - 1 + 1 = u.1.length := by
    have := boundary_length_pos u.2
    omega
  rw [subcriticalDaryBoundaryStartWeight_eq,
    ← Theorem9.rhoMinus_eq, ← Theorem9.rhoPlus_eq]
  have hlenZ : ((u.1.length - 1 : ℕ) : ℤ) + 1 = (u.1.length : ℤ) := by
    exact_mod_cast hlen
  simp only [hlenZ, zpow_neg, zpow_natCast, discriminant, div_eq_mul_inv, mul_assoc]

/-- Every boundary contribution is strictly positive in the subcritical regime. -/
private theorem subcriticalBoundaryWeight_pos (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) (A : Finset Address) (hroot : [] ∈ A) :
    0 < ∑ u : ↥(criticalDaryBoundary d A),
      subcriticalDaryBoundaryStartWeight d hd lam hlam hsub (u.1.length - 1) := by
  obtain ⟨u, hu⟩ := boundary_nonempty d (by omega) A hroot
  let _ : Nonempty ↥(criticalDaryBoundary d A) := ⟨⟨u, hu⟩⟩
  obtain ⟨hm, hmp⟩ := roots_pos_lt d hd lam hlam hsub
  have hsqrt : 0 < Real.sqrt (discriminant d lam) := by
    unfold rhoMinus rhoPlus at hmp
    linarith
  have hbase := add_pos hm hlam
  have hbase_lt : rhoMinus d lam + lam < rhoPlus d lam + lam := by linarith
  apply Finset.sum_pos
  · intro b _
    rw [subcriticalDaryBoundaryStartWeight_eq,
      ← Theorem9.rhoMinus_eq, ← Theorem9.rhoPlus_eq]
    change 0 < subcriticalRootConstant d hd lam hlam hsub * lam /
      Real.sqrt (discriminant d lam) * _
    apply mul_pos (div_pos (mul_pos (subcriticalRootConstant_pos d hd lam hlam hsub) hlam) hsqrt)
    rw [zpow_neg, zpow_neg, sub_pos]
    have hpower : 0 < ((b.1.length - 1 : ℕ) : ℤ) + 1 := by positivity
    exact (inv_lt_inv₀ (zpow_pos (hbase.trans hbase_lt) _) (zpow_pos hbase _)).2
      (zpow_lt_zpow_left₀ hpower hbase.le hbase_lt)
  · exact Finset.univ_nonempty

/-- Theorem 5 (ii) for any law satisfying the finite-subtree rate specification. -/
theorem theorem_5_ii_proof (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < criticalRate d) (C₁ : ℝ)
    (hC₁ : ∀ μ : Measure ChaseEscapePath, IsChaseEscapeLaw (daryTree d) lam {[]} μ →
      (fun n : ℕ => infectedTail μ n) ~[atTop]
        fun n : ℕ => C₁ * (n : ℝ) ^ (-subcriticalExponent d lam))
    (A : Finset Address) (hroot : [] ∈ A)
    (hpresent : ∀ u ∈ A, Present (daryTree d) u) (hconn : ∀ u ∈ A, u.dropLast ∈ A)
    (μ : Measure ChaseEscapePath) (hμ : IsChaseEscapeLaw (daryTree d) lam A μ) :
    (fun n : ℕ => infectedTail μ n) ~[atTop]
      fun n : ℕ => C₁ * (lam / Real.sqrt (discriminant d lam)) *
        (∑ᶠ u ∈ outerBoundary (daryTree d) A,
          (((rhoMinus d lam + lam) ^ u.length)⁻¹ - ((rhoPlus d lam + lam) ^ u.length)⁻¹)) *
        (n : ℝ) ^ (-subcriticalExponent d lam) := by
  rw [Theorem9.criticalRate_eq] at hsub
  have hA : IsCriticalDaryInitialSet d A :=
    ⟨hroot, fun u hu => (present_daryTree d u).mp (hpresent u hu), hconn⟩
  have hlim := tendsto_subcriticalDaryConnectedFiniteSetTail d hd lam hlam hsub A hA
  simp_rw [subcriticalTail_eq d hd lam hlam hsub A hroot hpresent hconn μ hμ,
    ← subcriticalExponent_eq d hd lam hlam hsub] at hlim
  obtain ⟨hm, hmp⟩ := roots_pos_lt d hd lam hlam hsub
  have hpos : 0 < subcriticalExponent d lam := by
    rw [subcriticalExponent_eq d hd lam hlam hsub, ← Theorem9.rhoPlus_eq, ← Theorem9.rhoMinus_eq]
    exact div_pos (hm.trans hmp) hm
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ subcriticalExponent d lam) atTop atTop :=
    (tendsto_rpow_atTop hpos).comp tendsto_natCast_atTop_atTop
  have h := Theorem9.isEquivalent_mul_inv_of_tendsto
    (fun n => infectedTail μ n) (fun n => (n : ℝ) ^ subcriticalExponent d lam) _
    (subcriticalBoundaryWeight_pos d hd lam hlam hsub A hroot).ne' hpow hlim
  simpa only [subcriticalBoundaryWeight_eq d hd lam hlam hsub A hpresent hconn,
    rootConstant_eq d hd lam hlam hsub C₁ hC₁, Real.rpow_neg (Nat.cast_nonneg _)] using h

end PredatorPreyTrees.Theorem5
