/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PredatorPreyTrees.Defs
public import BGW.Probability.ExponentialSums
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration

/-!
# Corollary 7

For every nonempty prefix, the walk position is the parent's removal time minus the
prefix's birth time. This identifies the surviving labels with the individuals born.

Finitely many born labels have a common finite upper bound on their removal times.
Conversely, at a time with nobody alive, induction along every born label's prefixes
shows that all of them have already been born by that time.

To prove non-explosion, group potential births by the sum of their child indices.
This is the number of independent exponential waiting times in the birth time.
There are at most `2^n` labels of cost `n`, and the Laplace transform at `3 * lam`
gives a factor `(1/4)^n` in the probability of birth by a fixed time.
Borel–Cantelli gives finiteness at each integer horizon, hence at all finite times.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace PredatorPreyTrees.Corollary7

open BGW.LocallyFinite

/-- The nonempty prefix's position is the parent's removal time minus its birth time. -/
private theorem walk_take_succ (ω : BAField) (u : Address) {k : ℕ} (hk : k < u.length) :
    baWalk ω (u.take (k + 1)) =
      removalTime ω (u.take k) - birthTime ω (u.take (k + 1)) := by
  unfold baWalk removalTime birthTime arrivalTime
  rw [List.length_take_of_le (Nat.succ_le_of_lt hk),
    List.length_take_of_le (Nat.le_of_lt hk), Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hlt : i < k + 1 := Finset.mem_range.mp hi
  rw [List.take_take, List.take_take, Nat.min_eq_left hlt.le,
    Nat.min_eq_left (Nat.le_of_lt_succ hlt)]

/-- Surviving the walk's barrier is equivalent to being born. -/
private theorem isBorn_iff_mem_survivors (ω : BAField) (u : Address) :
    IsBorn ω u ↔ u ∈ baSurvivors ω := by
  change (_ ∧ _) ↔ (_ ∧ _)
  apply and_congr_right
  intro _
  constructor
  · intro h k hk
    cases k with
    | zero => simp [baWalk]
    | succ k =>
      have hlt : k < u.length := Nat.lt_of_succ_lt_succ (Finset.mem_range.mp hk)
      rw [walk_take_succ ω u hlt, sub_nonneg]
      exact h k (Finset.mem_range.mpr hlt)
  · intro h k hk
    have hlt := Finset.mem_range.mp hk
    have hpos := h (k + 1) (Finset.mem_range.mpr (Nat.succ_lt_succ hlt))
    rwa [walk_take_succ ω u hlt, sub_nonneg] at hpos

/-- A prefix of a born individual was also born. -/
private theorem born_take {ω : BAField} {u : Address} (hu : IsBorn ω u) {k : ℕ}
    (hk : k ≤ u.length) : IsBorn ω (u.take k) := by
  refine ⟨fun j hj => hu.1 j (List.mem_of_mem_take hj), ?_⟩
  intro i hi
  rw [List.length_take_of_le hk] at hi
  have hik := Finset.mem_range.mp hi
  rw [List.take_take, List.take_take, Nat.min_eq_left (Nat.succ_le_of_lt hik),
    Nat.min_eq_left (Nat.le_of_lt hik)]
  exact hu.2 i (Finset.mem_range.mpr (hik.trans_le hk))

/-- If nobody is alive at time `t`, every born label has birth time at most `t`. -/
private theorem birthTime_le_of_no_alive {ω : BAField} {t : ℝ≥0}
    (ht : ∀ u, baPath ω t u ≠ .I) {u : Address} (hu : IsBorn ω u) :
    birthTime ω u ≤ (t : ℝ) := by
  have hprefix (k : ℕ) (hk : k ≤ u.length) : birthTime ω (u.take k) ≤ (t : ℝ) := by
    induction k with
    | zero => simp [birthTime]
    | succ k ih =>
      have hle : k ≤ u.length := (Nat.le_succ k).trans hk
      have hb := ih hle
      have hr : removalTime ω (u.take k) ≤ (t : ℝ) := by
        by_contra hn
        exact ht (u.take k) (by simp [baPath, born_take hu hle, hn, hb])
      exact (hu.2 k (Finset.mem_range.mpr (Nat.lt_of_succ_le hk))).trans hr
  simpa using hprefix u.length le_rfl

/-- After a common upper bound on all removal times, the finite population is extinct. -/
private theorem extinct_of_finite_survivors {ω : BAField} (h : (baSurvivors ω).Finite) :
    BAExtinct ω := by
  obtain ⟨b, hb⟩ := (h.image (removalTime ω)).bddAbove
  let t : ℝ≥0 := ⟨max b 0, le_max_right _ _⟩
  refine ⟨t, ?_⟩
  intro u
  by_cases hu : IsBorn ω u
  · have hr : removalTime ω u ≤ (t : ℝ) :=
      (hb ⟨u, (isBorn_iff_mem_survivors ω u).mp hu, rfl⟩).trans (le_max_left _ _)
    simp [baPath, hu, hr]
  · simp [baPath, hu]

section NonExplosion

variable {κ : Measure ℝ} [IsProbabilityMeasure κ] {lam : ℝ}

/-- The field's waiting time at an address and an arrival index. -/
private def waitingTime (p : Address × ℕ) (ω : BAField) : ℝ := (ω p.1).2 p.2

/-- Each address's full stream of waiting times has the exponential product law. -/
private theorem map_stream (hlam : 0 < lam) (u : Address) :
    (baFieldLaw κ lam).map (fun ω => (ω u).2) =
      Measure.infinitePi (fun _ : ℕ => expMeasure lam) := by
  let : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  change (baFieldLaw κ lam).map (Prod.snd ∘ fun ω : BAField => ω u) = _
  rw [← Measure.map_map measurable_snd (measurable_pi_apply u)]
  unfold baFieldLaw
  rw [Measure.infinitePi_map_eval, Measure.map_snd_prod, measure_univ, one_smul]

/-- Every inter-arrival time has the exponential marginal law. -/
private theorem map_waitingTime (hlam : 0 < lam) (p : Address × ℕ) :
    (baFieldLaw κ lam).map (waitingTime p) = expMeasure lam := by
  let : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  change (baFieldLaw κ lam).map ((fun f : ℕ → ℝ => f p.2) ∘ fun ω => (ω p.1).2) = _
  rw [← Measure.map_map (measurable_pi_apply _) (measurable_pi_apply p.1).snd,
    map_stream hlam, Measure.infinitePi_map_eval]

/-- The waiting times are jointly independent over both addresses and arrival indices. -/
private theorem indep_waitingTime (hlam : 0 < lam) :
    iIndepFun waitingTime (baFieldLaw κ lam) := by
  let : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  refine iIndepFun_uncurry' (X := fun u i => waitingTime (u, i))
    (fun u i => (measurable_pi_apply i).comp (measurable_pi_apply u).snd) ?_ ?_
  · exact iIndepFun_infinitePi (X := fun _ => Prod.snd) (fun _ => measurable_snd)
  · intro u
    let : IsProbabilityMeasure (baFieldLaw κ lam) := by
      unfold baFieldLaw
      infer_instance
    have hm (i : ℕ) : Measurable (waitingTime (u, i)) :=
      (measurable_pi_apply i).comp (measurable_pi_apply u).snd
    apply (iIndepFun_iff_map_fun_eq_infinitePi_map hm).mpr
    change (baFieldLaw κ lam).map (fun ω => (ω u).2) =
      Measure.infinitePi (fun i => (baFieldLaw κ lam).map (waitingTime (u, i)))
    simp only [map_stream hlam, map_waitingTime hlam]

/-- The indices in the sum for a potential birth address come from distinct field coordinates. -/
private def birthCoord {n : ℕ} (c : Composition n)
    (p : Σ i : Fin c.length, Fin (c.blocksFun i)) : Address × ℕ :=
  (c.blocks.take p.1, p.2)

/-- A different prefix length or arrival index gives a different clock. -/
private theorem birthCoord_injective {n : ℕ} (c : Composition n) :
    Function.Injective (birthCoord c) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  have ht := congrArg (List.length ∘ Prod.fst) h
  change (c.blocks.take i).length = (c.blocks.take i').length at ht
  rw [List.length_take_of_le i.isLt.le, List.length_take_of_le i'.isLt.le] at ht
  obtain rfl : i = i' := Fin.ext ht
  have hj : (j : ℕ) = j' := congrArg Prod.snd h
  rw [show j = j' from Fin.ext hj]

/-- A potential birth time sums the clocks indexed by the composition's blocks. -/
private theorem birthTime_eq_sum {n : ℕ} (c : Composition n) (ω : BAField) :
    birthTime ω c.blocks = ∑ p, waitingTime (birthCoord c p) ω := by
  unfold birthTime arrivalTime
  rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  have hi : c.blocks.getD i 0 = c.blocksFun i := by
    simp [Composition.blocksFun, List.getD_eq_getElem?_getD]
  rw [hi, ← Fin.sum_univ_eq_sum_range]
  rfl

/-- The Laplace transform factors once for each inter-arrival time in the birth time. -/
private theorem birthTime_laplace (hlam : 0 < lam) {n : ℕ} (c : Composition n) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp ((-3 * lam) * birthTime ω c.blocks))
      ∂baFieldLaw κ lam = (1 / 4 : ℝ≥0∞) ^ n := by
  classical
  let X (p : Σ i : Fin c.length, Fin (c.blocksFun i)) (ω : BAField) : ℝ≥0∞ :=
    ENNReal.ofReal (Real.exp ((-3 * lam) * waitingTime (birthCoord c p) ω))
  have hg : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp ((-3 * lam) * x))) :=
    by fun_prop
  have hm (p : Σ i : Fin c.length, Fin (c.blocksFun i)) :
      Measurable (waitingTime (birthCoord c p)) :=
    (measurable_pi_apply _).comp (measurable_pi_apply _).snd
  have hind : iIndepFun X (baFieldLaw κ lam) :=
    ((indep_waitingTime (κ := κ) hlam).precomp (birthCoord_injective c)).comp
      (fun _ x => ENNReal.ofReal (Real.exp ((-3 * lam) * x))) (fun _ => hg)
  have hfactor (p : Σ i : Fin c.length, Fin (c.blocksFun i)) :
      ∫⁻ ω, X p ω ∂baFieldLaw κ lam = (1 / 4 : ℝ≥0∞) := by
    change (∫⁻ ω, ENNReal.ofReal (Real.exp ((-3 * lam) * waitingTime (birthCoord c p) ω))
      ∂baFieldLaw κ lam) = _
    rw [← lintegral_map hg (hm p), map_waitingTime hlam,
      BGW.Probability.lintegral_exp_mul_expMeasure hlam (by linarith)]
    have hratio : lam / (lam - -3 * lam) = 1 / 4 := by
      field_simp
      ring
    rw [hratio, ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  calc
    _ = ∫⁻ ω, ∏ p, X p ω ∂baFieldLaw κ lam := by
      apply lintegral_congr
      intro ω
      rw [birthTime_eq_sum, Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg
        (fun _ _ => (Real.exp_pos _).le)]
    _ = ∏ p, ∫⁻ ω, X p ω ∂baFieldLaw κ lam :=
      lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ X hind (fun p => hg.comp (hm p))
    _ = _ := by
      simp only [hfactor, Finset.prod_const, Finset.card_univ,
        Fintype.card_congr c.blocksFinEquiv, Fintype.card_fin]

/-- Exponential Markov bounds the probability of a potential birth by a fixed horizon. -/
private theorem measure_birthTime_le (hlam : 0 < lam) (t : ℝ) {n : ℕ} (c : Composition n) :
    baFieldLaw κ lam {ω | birthTime ω c.blocks ≤ t} ≤
      ENNReal.ofReal (Real.exp (3 * lam * t)) * (1 / 4 : ℝ≥0∞) ^ n := by
  have hm : Measurable (fun ω => birthTime ω c.blocks) := by
    unfold birthTime arrivalTime
    exact Finset.measurable_sum _ fun i _ =>
      Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).comp (measurable_pi_apply _).snd
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (3 * lam * (t - birthTime ω c.blocks)))
        ∂baFieldLaw κ lam := by
      apply meas_le_lintegral₀ (by fun_prop)
      intro ω hω
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr
        (mul_nonneg (by positivity) (sub_nonneg.mpr hω)))
    _ = _ := by
      rw [← birthTime_laplace (κ := κ) hlam c, ← lintegral_const_mul _ (by fun_prop)]
      apply lintegral_congr
      intro ω
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      ring

/-- Almost surely only finitely many labels have potential birth time by each real horizon. -/
private theorem ae_finite_potential_births (hlam : 0 < lam) :
    ∀ᵐ ω ∂baFieldLaw κ lam, ∀ t : ℝ, {u | IsLabel u ∧ birthTime ω u ≤ t}.Finite := by
  classical
  have hnat (t : ℕ) : ∀ᵐ ω ∂baFieldLaw κ lam, {u | IsLabel u ∧ birthTime ω u ≤ (t : ℝ)}.Finite := by
    let s (n : ℕ) : Set BAField := ⋃ c : Composition n, {ω | birthTime ω c.blocks ≤ (t : ℝ)}
    let C : ℝ≥0∞ := ENNReal.ofReal (Real.exp (3 * lam * t))
    have hbound (n : ℕ) : baFieldLaw κ lam (s n) ≤ C * (2⁻¹ : ℝ≥0∞) ^ n := by
      calc
        _ ≤ ∑ c : Composition n, baFieldLaw κ lam {ω | birthTime ω c.blocks ≤ (t : ℝ)} :=
          measure_iUnion_fintype_le _ _
        _ ≤ ∑ _ : Composition n, C * (1 / 4 : ℝ≥0∞) ^ n :=
          Finset.sum_le_sum fun c _ => measure_birthTime_le hlam t c
        _ = (2 : ℝ≥0∞) ^ (n - 1) * (C * (1 / 4 : ℝ≥0∞) ^ n) := by
          simp [composition_card]
        _ ≤ (2 : ℝ≥0∞) ^ n * (C * (1 / 4 : ℝ≥0∞) ^ n) :=
          mul_le_mul_left (pow_le_pow_right₀ (show (1 : ℝ≥0∞) ≤ 2 by norm_num)
            (Nat.sub_le n 1)) _
        _ = _ := by
          rw [mul_left_comm, ← mul_pow]
          have h : (2 : ℝ≥0∞) * (1 / 4) = 2⁻¹ := by
            calc
              _ = ENNReal.ofReal (2 * (1 / 4)) := by
                rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]
                norm_num
              _ = ENNReal.ofReal (1 / 2) := by norm_num
              _ = _ := by
                rw [ENNReal.ofReal_div_of_pos (by norm_num)]
                norm_num
          rw [h]
    have hsum : (∑' n, baFieldLaw κ lam (s n)) ≠ ∞ := by
      apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hbound)
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num)
    filter_upwards [ae_finite_setOfPred_mem hsum] with ω hω
    refine (hω.biUnion (t := fun n => Set.range (Composition.blocks (n := n))) fun n _ =>
      Set.finite_range _).subset ?_
    intro u hu
    let c : Composition u.sum := ⟨u, fun hj => hu.1 _ hj, rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨u.sum, Set.mem_iUnion.mpr ⟨c, hu.2⟩, c, rfl⟩
  filter_upwards [ae_all_iff.mpr hnat] with ω hω t
  obtain ⟨k, hk⟩ := exists_nat_ge t
  exact (hω k).subset fun _ hu => ⟨hu.1, hu.2.trans hk⟩

end NonExplosion

/-- Non-explosion turns absence of living individuals into finiteness of the killed walk.
The timer support hypothesis is included for Corollary 7. The pathwise arguments only use
the birth comparison and the definition of the alive state. -/
theorem ae_extinct_iff_finite (κ : Measure ℝ) [IsProbabilityMeasure κ]
    (_hκ : κ (Set.Iic 0) = 0) (lam : ℝ) (hlam : 0 < lam) :
    ∀ᵐ ω ∂baFieldLaw κ lam, BAExtinct ω ↔ (baSurvivors ω).Finite := by
  filter_upwards [ae_finite_potential_births (κ := κ) hlam] with ω hω
  refine ⟨?_, extinct_of_finite_survivors⟩
  rintro ⟨t, ht⟩
  refine (hω t).subset fun u hu => ?_
  have hb := (isBorn_iff_mem_survivors ω u).mpr hu
  exact ⟨hb.1, birthTime_le_of_no_alive ht hb⟩

end PredatorPreyTrees.Corollary7
