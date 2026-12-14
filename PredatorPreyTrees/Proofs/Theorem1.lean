/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PredatorPreyTrees.RateLaw

/-!
# Helper results for `Theorem1`

The exponential-clock construction in `PredatorPreyTrees.Defs` is definitionally the library's
construction after expanding its list sums. This module records those pointwise identities and
applies the library's uniqueness theorem for chase--escape rate laws.
-/

@[expose] public section

namespace PredatorPreyTrees.Theorem1

open MeasureTheory BGW.LocallyFinite BGW.BranchingRandomWalk
open scoped BigOperators

/-- The public recovery walk is the library's accumulated recovery time. -/
lemma recoveryWalk_eq (x : ℝ) (c : Address → ℝ × ℝ) (u : Address) :
    recoveryWalk x c u = chaseEscapeRecoveryTime x c u := by
  unfold recoveryWalk chaseEscapeRecoveryTime
  exact congrArg (x + ·)
    (Fin.sum_univ_eq_sum_range (fun k => (c (u.take k)).1) (u.length + 1)).symm

/-- At the singleton root initial configuration, the public infection walk is the library's
accumulated infection time. -/
lemma infectionWalk_eq (c : Address → ℝ × ℝ) (u : Address) :
    infectionWalk c u = chaseEscapeInfectionTime {[]} c u := by
  induction u using List.reverseRecOn with
  | nil => simp [infectionWalk, chaseEscapeInfectionTime]
  | append_singleton v j ih =>
      have hlast : (v ++ [j]).take (v.length + 1) = v ++ [j] := by simp
      have hsum : (∑ k ∈ Finset.range v.length,
          (c ((v ++ [j]).take (k + 1))).2) = infectionWalk c v := by
        unfold infectionWalk
        apply Finset.sum_congr rfl
        intro k hk
        rw [List.take_append_of_le_length]
        simp only [Finset.mem_range] at hk
        omega
      simp only [infectionWalk, List.length_append, List.length_singleton,
        Finset.sum_range_succ, hlast, hsum]
      change infectionWalk c v + (c (v ++ [j])).2 =
        chaseEscapeInfectionTime {[]} c (v ++ [j])
      rw [ih]
      simp [chaseEscapeInfectionTime]

/-- For the singleton root initial configuration, nonnegativity of the public gap walk is exactly
the library's weak survival gate. -/
lemma survivalGate_iff_gapNonneg (x : ℝ) (c : Address → ℝ × ℝ) (u : Address) :
    chaseEscapeSurvivalGate {[]} x c u ↔ 0 ≤ gapWalk x c u := by
  induction u using List.reverseRecOn with
  | nil => simp [chaseEscapeSurvivalGate, gapWalk, infectionWalk]
  | append_singleton v j ih =>
      have hsum : (∑ k : Fin (v ++ [j]).length, (c ((v ++ [j]).take k.val)).1) =
          (∑ k : Fin v.length, (c (v.take k.val)).1) + (c v).1 := by
        rw [List.length_append, List.length_singleton, Fin.sum_univ_castSucc]
        simp [List.take_append_of_le_length, Nat.le_of_lt]
      have hparent : recoveryWalk x c v =
          x + ∑ k : Fin (v ++ [j]).length, (c ((v ++ [j]).take k.val)).1 := by
        rw [recoveryWalk_eq]
        unfold chaseEscapeRecoveryTime
        rw [hsum, Fin.sum_univ_castSucc]
        simp
      simp only [chaseEscapeSurvivalGate, Finset.mem_singleton,
        List.append_eq_nil_iff, List.cons_ne_nil, and_false, false_or]
      rw [← hparent, ← infectionWalk_eq]
      simp [gapWalk, sub_nonneg]

/-- Survival along all ancestors in the library is the public ancestor-closed nonnegativity
condition on the gap walk. -/
lemma survives_iff_gapNonneg (T : Tree) (x : ℝ) (c : Address → ℝ × ℝ) (u : Address) :
    chaseEscapeSurvives T {[]} x c u ↔ Present T u ∧ GapNonneg x c u := by
  unfold chaseEscapeSurvives GapNonneg
  apply and_congr_right
  intro _
  apply forall_congr'
  intro k
  apply imp_congr_right
  intro _
  exact survivalGate_iff_gapNonneg x c (u.take k)

/-- The library's singleton-root exponential-clock path equals the public coupling path for every
clock field, time, and address. -/
lemma clockPath_eq_couplingPath (T : Tree) (x : ℝ) :
    chaseEscapeClockPath T {[]} x = couplingPath T x := by
  funext c t u
  unfold chaseEscapeClockPath couplingPath
  rw [survives_iff_gapNonneg, recoveryWalk_eq, infectionWalk_eq]
  by_cases hS : Present T u ∧ GapNonneg x c u
  · by_cases hR : chaseEscapeRecoveryTime x c u ≤ t
    · simp [hS, hR, not_lt_of_ge hR]
    · have ht : t < chaseEscapeRecoveryTime x c u := lt_of_not_ge hR
      simp [hS, hR, ht]
  · simp [hS]

/-- **Theorem 1:** a singleton-root chase--escape law is the law of the public exponential-clock
coupling path. -/
theorem coupling_law (T : Tree) (lam : ℝ) (hlam : 0 < lam) (μ : Measure ChaseEscapePath)
    (hμ : IsChaseEscapeLaw T lam {[]} μ) :
    μ = (clockLaw lam).map (couplingPath T 0) := by
  calc
    μ = chaseEscapeClockPathLaw T lam {[]} 0 :=
      chaseEscapeCTMC_eq_clockCoupling T lam hlam μ ((isChaseEscapeLaw_iff T lam {[]} μ).mp hμ)
    _ = (clockLaw lam).map (couplingPath T 0) := by
      unfold chaseEscapeClockPathLaw clockLaw
      rw [clockPath_eq_couplingPath]

end PredatorPreyTrees.Theorem1
