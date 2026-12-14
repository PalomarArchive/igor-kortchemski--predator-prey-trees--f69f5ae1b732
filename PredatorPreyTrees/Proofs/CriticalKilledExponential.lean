/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PredatorPreyTrees.Proofs.CriticalKilled
public import BGW.Probability.ExponentialResidual
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Exponential clock estimates

Renewal estimates for the expected exponential weight of the arrivals of a Poisson clock up to
a time budget, used for Theorem 8.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set BGW.Probability
open scoped ENNReal

namespace PredatorPreyTrees.CriticalKilled

/-- A fixed coordinate and a reindexed subfamily of other coordinates have product law. -/
theorem measurePreserving_eval_and_reindex {ι σ A : Type*} [MeasurableSpace A]
    (M : Measure A) [IsProbabilityMeasure M] (a : ι) (f : σ → ι)
    (hf : Function.Injective f) (ha : ∀ s, f s ≠ a) :
    MeasurePreserving (fun ω : ι → A => (ω a, fun s => ω (f s)))
      (Measure.infinitePi fun _ : ι => M)
      (M.prod (Measure.infinitePi fun _ : σ => M)) := by
  refine ⟨by fun_prop, ?_⟩
  have hd : Disjoint ({a} : Set ι) (Set.range f) := by
    exact Set.disjoint_left.mpr fun i hi ⟨s, hs⟩ => ha s (hs.trans (Set.mem_singleton_iff.mp hi))
  have hind := (iIndepFun_infinitePi (P := fun _ : ι => M)
    (X := fun _ x => x) (fun _ => measurable_id)).indepFun_set _ _ hd
      (fun i => measurable_pi_apply i)
  have hc : IndepFun (fun ω : ι → A => ω a) (fun ω : ι → A => fun s => ω (f s))
      (Measure.infinitePi fun _ : ι => M) :=
    hind.comp (measurable_pi_apply (⟨a, rfl⟩ : ({a} : Set ι)))
      (Measurable.of_eval fun s => measurable_pi_apply
        (⟨f s, Set.mem_range_self s⟩ : Set.range f))
  have hmap := hc.map_prod_eq_prod_map_map (measurable_pi_apply a).aemeasurable
    (Measurable.of_eval fun s => measurable_pi_apply (f s)).aemeasurable
  rw [Measure.infinitePi_map_eval, Measure.map_infinitePi_infinitePi_of_inj hf] at hmap
  exact hmap

/-- A single exponential clock renews the expected sum of exponential weights at arrival
times before the time budget is exhausted. -/
private theorem lintegral_one_clock (lam θ : ℝ) (hlam : 0 < lam) (hθ : 0 < θ) (x : ℝ) :
    (∫⁻ e, (if 0 ≤ x - e then ENNReal.ofReal (Real.exp (θ * (x - e))) else 0) +
      ENNReal.ofReal ((lam / θ) * (Real.exp (θ * (x - e)) - 1)) ∂expMeasure lam) =
      ENNReal.ofReal ((lam / θ) * (Real.exp (θ * x) - 1)) := by
  have hpos (t : ℝ) (ht : 0 ≤ t) : 0 ≤ lam / θ * (Real.exp (θ * t) - 1) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (Real.one_le_exp (by positivity)))
  have hneg (t : ℝ) (ht : t < 0) : lam / θ * (Real.exp (θ * t) - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hθ.le ht.le)))
  have hm : Measurable (fun e : ℝ =>
      (if 0 ≤ x - e then ENNReal.ofReal (Real.exp (θ * (x - e))) else 0) +
        ENNReal.ofReal ((lam / θ) * (Real.exp (θ * (x - e)) - 1))) :=
    (Measurable.ite (measurableSet_le measurable_const (by fun_prop))
      (by fun_prop) measurable_const).add (by fun_prop)
  by_cases hx : 0 ≤ x
  · let g : ℝ → ℝ := fun e => lam * Real.exp (-lam * e) *
        (Real.exp (θ * (x - e)) + lam / θ * (Real.exp (θ * (x - e)) - 1))
    have hg : Continuous g := by unfold g; fun_prop
    change (∫⁻ e, _ ∂volume.withDensity (exponentialPDF lam)) = _
    rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_exponentialPDF _) hm]
    have heq : (exponentialPDF lam * fun e =>
        (if 0 ≤ x - e then ENNReal.ofReal (Real.exp (θ * (x - e))) else 0) +
          ENNReal.ofReal ((lam / θ) * (Real.exp (θ * (x - e)) - 1))) =
        (Set.Icc 0 x).indicator (fun e => ENNReal.ofReal (g e)) := by
      funext e
      by_cases he : 0 ≤ e
      · rw [Pi.mul_apply, exponentialPDF_of_nonneg he]
        by_cases hex : e ≤ x
        · have hs : 0 ≤ x - e := sub_nonneg.mpr hex
          rw [Set.indicator_of_mem (show e ∈ Set.Icc 0 x from ⟨he, hex⟩), ite_eq_left hs,
            ← ENNReal.ofReal_add (Real.exp_pos _).le (hpos _ hs),
            ← ENNReal.ofReal_mul (by positivity)]
          simp only [g, neg_mul]
        · have hs : x - e < 0 := sub_neg.mpr (lt_of_not_ge hex)
          rw [Set.indicator_of_notMem (fun h => hex h.2), ite_eq_right hs.not_ge,
            ENNReal.ofReal_eq_zero.mpr (hneg _ hs), add_zero, mul_zero]
      · rw [Pi.mul_apply, exponentialPDF_of_neg (lt_of_not_ge he), zero_mul,
          Set.indicator_of_notMem (fun h => he h.1)]
    rw [heq, lintegral_indicator measurableSet_Icc,
      ← ofReal_integral_eq_lintegral_ofReal (hg.integrableOn_Icc)]
    · congr 1
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx]
      let F : ℝ → ℝ := fun e =>
        -(lam / θ) * Real.exp (-lam * e) * (Real.exp (θ * (x - e)) - 1)
      have hd (e : ℝ) : HasDerivAt F (g e) e := by
        have h₁ := ((hasDerivAt_id e).const_mul (-lam)).exp
        have h₂ := (((hasDerivAt_id e).const_sub x).const_mul θ).exp.sub_const 1
        have h := (h₁.const_mul (-(lam / θ))).mul h₂
        change HasDerivAt F _ e at h
        convert h using 1
        unfold g
        simp only [id_eq, mul_one]
        field_simp
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun e _ => hd e)
        (hg.intervalIntegrable 0 x)]
      simp [F, neg_mul]
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with e he
      exact mul_nonneg (by positivity) (add_nonneg (Real.exp_pos _).le
        (hpos _ (sub_nonneg.mpr he.2)))
  · rw [ENNReal.ofReal_eq_zero.mpr (hneg x (lt_of_not_ge hx))]
    apply lintegral_eq_zero_iff hm |>.mpr
    filter_upwards [BGW.Probability.expMeasure_ae_nonneg hlam] with e he
    have hs : x - e < 0 := by linarith
    simp [hs.not_ge, ENNReal.ofReal_eq_zero.mpr (hneg _ hs)]

/-- The expected discounted mass of the arrivals up to a time budget is at most the
integrated exponential weight at Poisson rate `lam`. -/
theorem lintegral_arrival_weight_le (lam θ : ℝ) (hlam : 0 < lam) (hθ : 0 < θ)
    (x : ℝ) :
    (∫⁻ e : ℕ → ℝ, ∑' j : ℕ,
      (if 0 ≤ x - ∑ i ∈ Finset.range (j + 1), e i then
        ENNReal.ofReal (Real.exp (θ * (x - ∑ i ∈ Finset.range (j + 1), e i))) else 0)
      ∂Measure.infinitePi (fun _ : ℕ => expMeasure lam)) ≤
      ENNReal.ofReal ((lam / θ) * (Real.exp (θ * x) - 1)) := by
  classical
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let P := Measure.infinitePi (fun _ : ℕ => expMeasure lam)
  let weight (z : ℝ) := if 0 ≤ z then ENNReal.ofReal (Real.exp (θ * z)) else 0
  have hw : Measurable weight :=
    Measurable.ite measurableSet_Ici (by fun_prop) measurable_const
  let reward (n : ℕ) (x : ℝ) (e : ℕ → ℝ) :=
    ∑ j ∈ Finset.range n, weight (x - ∑ i ∈ Finset.range (j + 1), e i)
  have hm (n : ℕ) : Measurable (fun p : ℝ × (ℕ → ℝ) => reward n p.1 p.2) := by
    apply Finset.measurable_sum
    intro j _
    exact hw.comp (by fun_prop)
  have hstep (n : ℕ) (x : ℝ) (e : ℕ → ℝ) :
      reward (n + 1) x e = weight (x - e 0) + reward n (x - e 0) (e ∘ Nat.succ) := by
    simp only [reward, Finset.sum_range_succ' (n := n)]
    rw [add_comm]
    congr 1
    · simp
    · apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_range_succ' (n := j + 1), Function.comp_def]
      congr 1
      ring
  have hb (n : ℕ) (x : ℝ) :
      (∫⁻ e, reward n x e ∂P) ≤
        ENNReal.ofReal ((lam / θ) * (Real.exp (θ * x) - 1)) := by
    induction n generalizing x with
    | zero => simp [reward]
    | succ n ih =>
      have hp := measurePreserving_eval_and_reindex (expMeasure lam) 0 Nat.succ
        Nat.succ_injective (fun i => Nat.succ_ne_zero i)
      let H : ℝ × (ℕ → ℝ) → ℝ≥0∞ := fun p => weight (x - p.1) + reward n (x - p.1) p.2
      have hH : Measurable H := (hw.comp (measurable_const.sub measurable_fst)).add
        ((hm n).comp ((measurable_const.sub measurable_fst).prodMk measurable_snd))
      calc
        _ = ∫⁻ p, H p ∂(expMeasure lam).prod P := by
          rw [← hp.map_eq, lintegral_map hH hp.measurable]
          exact lintegral_congr (hstep n x)
        _ ≤ ∫⁻ e, weight (x - e) +
            ENNReal.ofReal ((lam / θ) * (Real.exp (θ * (x - e)) - 1)) ∂expMeasure lam := by
          rw [lintegral_prod _ hH.aemeasurable]
          apply lintegral_mono
          intro e
          change (∫⁻ v, weight (x - e) + reward n (x - e) v ∂P) ≤ _
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
          exact add_le_add_right (ih (x - e)) _
        _ = _ := lintegral_one_clock lam θ hlam hθ x
  change (∫⁻ e, ∑' j : ℕ, weight (x - ∑ i ∈ Finset.range (j + 1), e i) ∂P) ≤ _
  have hterm (j : ℕ) : Measurable (fun e : ℕ → ℝ =>
      weight (x - ∑ i ∈ Finset.range (j + 1), e i)) := hw.comp (by fun_prop)
  rw [lintegral_tsum (fun j => (hterm j).aemeasurable), ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun n => ?_
  rw [← lintegral_finsetSum _ (fun j _ => hterm j)]
  exact hb n x

end PredatorPreyTrees.CriticalKilled
