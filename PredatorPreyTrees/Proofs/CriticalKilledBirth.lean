/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PredatorPreyTrees.Proofs.CriticalKilledExponential

/-!
# Exponential weight lost to killing

Expected loss of exponential weight per surviving parent at an attained exponential moment,
and the resulting finiteness of the surviving set of the field, used for Theorem 8.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Classical

namespace PredatorPreyTrees.CriticalKilled

open BGW.LocallyFinite

/-- Exponential particle weight on the nonnegative half-line. -/
private def birthWeight (θ y : ℝ) : ℝ≥0∞ :=
  if 0 ≤ y then ENNReal.ofReal (Real.exp (θ * y)) else 0

/-- The expected weight of surviving children loses at least `lam / θ` per
surviving parent, provided the untruncated exponential intensity is one. -/
private theorem birth_weight_loss (κ : Measure ℝ) [IsProbabilityMeasure κ]
    (hκ : κ (Iic 0) = 0) {lam θ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ)
    (hi : Integrable (fun k => Real.exp (θ * k)) κ)
    (hmass : lam * mgf κ θ / θ = 1) {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal (lam / θ) +
      (∫⁻ r : ℝ × (ℕ → ℝ), ∑' j : ℕ, birthWeight θ
        (x + r.1 - ∑ i ∈ Finset.range (j + 1), r.2 i)
        ∂κ.prod (Measure.infinitePi (fun _ : ℕ => expMeasure lam))) ≤ birthWeight θ x := by
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let P := Measure.infinitePi (fun _ : ℕ => expMeasure lam)
  let c := ENNReal.ofReal (lam / θ)
  have hw : Measurable (birthWeight θ) :=
    Measurable.ite measurableSet_Ici (by fun_prop) measurable_const
  have hm : Measurable (fun r : ℝ × (ℕ → ℝ) => ∑' j : ℕ, birthWeight θ
      (x + r.1 - ∑ i ∈ Finset.range (j + 1), r.2 i)) :=
    Measurable.tsum fun j => hw.comp (by fun_prop)
  let F (k : ℝ) (e : ℕ → ℝ) := ∑' j : ℕ, birthWeight θ
    (x + k - ∑ i ∈ Finset.range (j + 1), e i)
  change c + (∫⁻ r : ℝ × (ℕ → ℝ), F r.1 r.2 ∂κ.prod P) ≤ _
  rw [lintegral_prod _ hm.aemeasurable]
  calc
    _ = ∫⁻ k, c + (∫⁻ e, F k e ∂P) ∂κ := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ ∫⁻ k, ENNReal.ofReal (lam / θ * Real.exp (θ * (x + k))) ∂κ := by
      apply lintegral_mono_ae
      have hk : ∀ᵐ k ∂κ, 0 < k := by simpa only [ae_iff, not_lt, Iic] using hκ
      filter_upwards [hk] with k hk
      refine (add_le_add_right (lintegral_arrival_weight_le lam θ hlam hθ (x + k)) c).trans_eq ?_
      dsimp only [c]
      rw [← ENNReal.ofReal_add (by positivity)
        (mul_nonneg (by positivity) (sub_nonneg.mpr (Real.one_le_exp (by positivity))))]
      congr 1
      ring
    _ = birthWeight θ x := by
      simp only [birthWeight, ite_eq_left hx]
      have heq : (fun k : ℝ => ENNReal.ofReal (lam / θ * Real.exp (θ * (x + k)))) =
          fun k => ENNReal.ofReal (lam / θ * Real.exp (θ * x)) *
            ENNReal.ofReal (Real.exp (θ * k)) := by
        funext k
        rw [← ENNReal.ofReal_mul (by positivity), mul_add, Real.exp_add, mul_assoc]
      rw [heq, lintegral_const_mul _ (by fun_prop),
        ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => (Real.exp_pos _).le),
        ← ENNReal.ofReal_mul (by positivity)]
      have hnorm : lam / θ * mgf κ θ = 1 := by
        rw [div_mul_eq_mul_div, hmass]
      change ENNReal.ofReal (lam / θ * Real.exp (θ * x) * mgf κ θ) = _
      rw [mul_right_comm, hnorm, one_mul]

/-- Number of descendants through the first `n` levels, starting at height `x`. -/
private def birthCount : ℕ → ℝ → BAField → ℝ≥0∞
  | 0, _, _ => 0
  | n + 1, x, ω =>
    if 0 ≤ x then
      1 + ∑' j : ℕ, birthCount n (x + (ω []).1 - arrivalTime ω [] (j + 1))
        (fun u => ω ((j + 1) :: u))
    else 0

/-- The finite-depth count is jointly measurable in the starting point and the field. -/
private theorem measurable_birthCount (n : ℕ) :
    Measurable (fun p : ℝ × BAField => birthCount n p.1 p.2) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hterm (j : ℕ) : Measurable (fun p : ℝ × BAField =>
        birthCount n (p.1 + (p.2 []).1 - arrivalTime p.2 [] (j + 1))
          (fun u => p.2 ((j + 1) :: u))) := by
      let F (p : ℝ × BAField) : ℝ × BAField :=
        (p.1 + (p.2 []).1 - arrivalTime p.2 [] (j + 1), fun u => p.2 ((j + 1) :: u))
      have hf : Measurable F := by unfold F arrivalTime; fun_prop
      exact ih.comp hf
    exact Measurable.ite (measurableSet_le measurable_const measurable_fst)
      (measurable_const.add (Measurable.tsum hterm)) measurable_const

/-- Every expected finite-depth count is bounded by the initial exponential weight
divided by the one-parent loss. -/
private theorem lintegral_birthCount_le (κ : Measure ℝ) [IsProbabilityMeasure κ]
    (hκ : κ (Iic 0) = 0) {lam θ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ)
    (hi : Integrable (fun k => Real.exp (θ * k)) κ)
    (hmass : lam * mgf κ θ / θ = 1) (n : ℕ) (x : ℝ) :
    ENNReal.ofReal (lam / θ) * (∫⁻ ω, birthCount n x ω ∂baFieldLaw κ lam) ≤ birthWeight θ x := by
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let M := κ.prod (Measure.infinitePi fun _ : ℕ => expMeasure lam)
  let P := baFieldLaw κ lam
  let _ : IsProbabilityMeasure P := by unfold P baFieldLaw; infer_instance
  let c := ENNReal.ofReal (lam / θ)
  induction n generalizing x with
  | zero => simp [birthCount]
  | succ n ih =>
    by_cases hx : 0 ≤ x
    · let f (j : ℕ) (r : ℝ × (ℕ → ℝ)) := x + r.1 - ∑ i ∈ Finset.range (j + 1), r.2 i
      let g (j : ℕ) (ω : BAField) := birthCount n (f j (ω [])) (fun u => ω ((j + 1) :: u))
      have hf (j : ℕ) : Measurable (f j) := by unfold f; fun_prop
      have hg (j : ℕ) : Measurable (g j) :=
        (measurable_birthCount n).comp
          (((hf j).comp (measurable_pi_apply [])).prodMk (by fun_prop))
      have hw : Measurable (birthWeight θ) :=
        Measurable.ite measurableSet_Ici (by fun_prop) measurable_const
      have hB (j : ℕ) : c * (∫⁻ ω, g j ω ∂P) ≤
          ∫⁻ r, birthWeight θ (f j r) ∂M := by
        let H (p : (ℝ × (ℕ → ℝ)) × BAField) := birthCount n (f j p.1) p.2
        have hH : Measurable H := (measurable_birthCount n).comp
          (((hf j).comp measurable_fst).prodMk measurable_snd)
        have hp := measurePreserving_eval_and_reindex M ([] : Address) (List.cons (j + 1))
          (fun _ _ h => (List.cons.inj h).2) (fun u => List.cons_ne_nil _ u)
        calc
          _ = c * (∫⁻ p, H p ∂M.prod P) := by
            have hmap : P.map (fun ω : BAField => (ω [], fun u => ω ((j + 1) :: u))) =
                M.prod P := hp.map_eq
            rw [← hmap, lintegral_map hH hp.measurable]
          _ ≤ _ := by
            rw [lintegral_prod _ hH.aemeasurable,
              ← lintegral_const_mul _ hH.lintegral_prod_right']
            exact lintegral_mono fun r => ih (f j r)
      calc
        _ = c + ∑' j, c * (∫⁻ ω, g j ω ∂P) := by
          change c * (∫⁻ ω, birthCount (n + 1) x ω ∂P) = _
          simp only [birthCount, ite_eq_left hx]
          change c * (∫⁻ ω, 1 + ∑' j, g j ω ∂P) = _
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_tsum (fun j => (hg j).aemeasurable), mul_add, mul_one, ENNReal.tsum_mul_left]
        _ ≤ c + (∫⁻ r, ∑' j, birthWeight θ (f j r) ∂M) := by
          have hm (j : ℕ) : Measurable (fun r => birthWeight θ (f j r)) := hw.comp (hf j)
          rw [lintegral_tsum (fun j => (hm j).aemeasurable)]
          exact add_le_add_right (ENNReal.tsum_le_tsum hB) _
        _ ≤ _ := birth_weight_loss κ hκ hlam hθ hi hmass hx
    · simp [birthCount, birthWeight, hx]

/-- Decompose the series over addresses into the root and all first-letter subseries. -/
private theorem tsum_address (G : Address → ℝ≥0∞) :
    ∑' u, G u = G [] + ∑' j : ℕ, ∑' u : Address, G (j :: u) := by
  let e : (ℕ × Address) ≃ {u : Address // u ≠ []} :=
    { toFun := fun p => ⟨p.1 :: p.2, List.cons_ne_nil _ _⟩
      invFun := fun u => match u with
        | ⟨[], h⟩ => (h rfl).elim
        | ⟨j :: v, _⟩ => (j, v)
      left_inv := fun _ => rfl
      right_inv := by
        intro u
        obtain ⟨u, h⟩ := u
        cases u with
        | nil => exact (h rfl).elim
        | cons j u => rfl }
  rw [ENNReal.tsum_eq_add_tsum_ite ([] : Address)]
  congr 1
  calc
    _ = ∑' u : Address, {u : Address | u ≠ []}.indicator G u := by
      exact tsum_congr fun u => by by_cases hu : u = [] <;> simp [hu]
    _ = ∑' u : {u : Address // u ≠ []}, G u :=
      (tsum_subtype (s := {u : Address | u ≠ []}) (f := G)).symm
    _ = _ := by
      rw [← e.tsum_eq (fun u => G u), ENNReal.tsum_prod']
      rfl

/-- Starting from an arbitrary height, the test on the nonempty prefixes of a cons
address is the test in the corresponding child field. -/
private theorem baWalk_cons (ω : BAField) (j : ℕ) (u : Address) :
    baWalk ω (j :: u) = (ω []).1 - arrivalTime ω [] j +
      baWalk (fun v => ω (j :: v)) u := by
  simp only [baWalk, List.length_cons, Finset.sum_range_succ', List.take_zero,
    List.take_succ_cons, List.getD_cons_zero, List.getD_cons_succ, arrivalTime]
  rw [add_comm]

/-- As in the frozen survival set, include the root and every prefix in the test. -/
private def BirthSurvives (x : ℝ) (ω : BAField) (u : Address) : Prop :=
  IsLabel u ∧ ∀ k ∈ Finset.range (u.length + 1), 0 ≤ x + baWalk ω (u.take k)

/-- Rewrite the ancestor test at a child using the starting point of that child. -/
private theorem birthSurvives_cons (x : ℝ) (ω : BAField) (j : ℕ) (u : Address) :
    BirthSurvives x ω (j :: u) ↔
      0 ≤ x ∧ 1 ≤ j ∧ BirthSurvives (x + (ω []).1 - arrivalTime ω [] j)
        (fun v => ω (j :: v)) u := by
  simp only [BirthSurvives, IsLabel, List.mem_cons, forall_eq_or_imp, List.length_cons,
    Finset.mem_range]
  constructor
  · rintro ⟨⟨hj, hu⟩, h⟩
    refine ⟨by simpa [baWalk] using h 0 (by omega), hj, hu, fun k hk => ?_⟩
    have h' := h (k + 1) (by omega)
    rw [List.take_succ_cons, baWalk_cons] at h'
    linarith
  · rintro ⟨hx, hj, hu, h⟩
    refine ⟨⟨hj, hu⟩, fun k hk => ?_⟩
    cases k with
    | zero => simpa [baWalk] using hx
    | succ k =>
      rw [List.take_succ_cons, baWalk_cons]
      have h' := h k (by omega)
      linarith

/-- The recursive count agrees with counting all surviving addresses of length below
the generation cutoff. -/
private theorem birthCount_eq_tsum (n : ℕ) (x : ℝ) (ω : BAField) :
    birthCount n x ω = ∑' u : Address, if u.length < n ∧ BirthSurvives x ω u then 1 else 0 := by
  classical
  induction n generalizing x ω with
  | zero => simp [birthCount]
  | succ n ih =>
    rw [tsum_address, birthCount]
    by_cases hx : 0 ≤ x
    · simp only [ite_eq_left hx, List.length_nil, Nat.zero_lt_succ, true_and,
        show BirthSurvives x ω [] from by simpa [BirthSurvives, IsLabel, baWalk] using hx]
      congr 1
      conv_rhs => rw [tsum_eq_zero_add' ENNReal.summable]
      simp only [birthSurvives_cons, hx, show ¬1 ≤ (0 : ℕ) by decide, false_and,
        and_false, ite_false, tsum_zero, zero_add]
      apply tsum_congr
      intro j
      rw [ih]
      simp
    · have hnot (u : Address) : ¬BirthSurvives x ω u := by
        intro h
        exact hx (by simpa [baWalk] using h.2 0 (by simp))
      simp [hx, hnot]

/-- At the critical exponential moment the killed birth-and-assassination walk has
finite total progeny, including when the moment is at the endpoint of its domain. -/
theorem ae_baSurvivors_finite (κ : Measure ℝ) [IsProbabilityMeasure κ]
    (hκ : κ (Iic 0) = 0) {lam θ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ)
    (hi : Integrable (fun k => Real.exp (θ * k)) κ)
    (hmass : lam * mgf κ θ / θ = 1) :
    ∀ᵐ ω ∂baFieldLaw κ lam, (baSurvivors ω).Finite := by
  classical
  let P := baFieldLaw κ lam
  let c := ENNReal.ofReal (lam / θ)
  have hc : c ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (div_pos hlam hθ))
  have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmono : Monotone (fun n => birthCount n 0) := by
    intro m n h ω
    change birthCount m 0 ω ≤ birthCount n 0 ω
    rw [birthCount_eq_tsum, birthCount_eq_tsum]
    exact ENNReal.tsum_le_tsum fun u => by
      by_cases hu : u.length < m ∧ BirthSurvives 0 ω u
      · simp [hu, hu.1.trans_le h]
      · simp [hu]
  have hm (n : ℕ) : Measurable (birthCount n 0) :=
    (measurable_birthCount n).comp (measurable_const.prodMk measurable_id)
  have hbound : (∫⁻ ω, ⨆ n, birthCount n 0 ω ∂P) ≤ 1 / c := by
    rw [lintegral_iSup hm hmono]
    refine iSup_le fun n => (ENNReal.le_div_iff_mul_le (.inl hc) (.inl hctop)).mpr ?_
    simpa [mul_comm, birthWeight] using lintegral_birthCount_le κ hκ hlam hθ hi hmass n 0
  have heq (ω : BAField) : (⨆ n, birthCount n 0 ω) =
      ∑' u : Address, if BirthSurvives 0 ω u then (1 : ℝ≥0∞) else 0 := by
    simp_rw [birthCount_eq_tsum]
    refine le_antisymm (iSup_le fun n => ENNReal.tsum_le_tsum fun u => ?_) ?_
    · by_cases hu : BirthSurvives 0 ω u
      · simp only [hu, and_true, ite_true]
        split <;> simp
      · simp [hu]
    · rw [ENNReal.tsum_eq_iSup_sum]
      refine iSup_le fun s => ?_
      let n := s.sup List.length + 1
      refine le_trans ?_ (le_iSup _ n)
      calc
        _ = ∑ u ∈ s, if u.length < n ∧ BirthSurvives 0 ω u then (1 : ℝ≥0∞) else 0 := by
          apply Finset.sum_congr rfl
          intro u hu
          have h : u.length < n := Nat.lt_succ_of_le (Finset.le_sup (f := List.length) hu)
          simp [h]
        _ ≤ _ := ENNReal.sum_le_tsum _
  have hs (ω : BAField) (u : Address) : BirthSurvives 0 ω u ↔ u ∈ baSurvivors ω := by
    simp [BirthSurvives, baSurvivors]
  have hcount (n : ℕ) (ω : BAField) : levelCount (baSurvivors ω) n =
      ∑' u : Address, if u.length = n ∧ BirthSurvives 0 ω u then (1 : ℝ≥0∞) else 0 := by
    let S : Set Address := {u ∈ baSurvivors ω | u.length = n}
    change (S.encard : ℝ≥0∞) = _
    rw [← ENNReal.tsum_set_one S, tsum_subtype (s := S) (f := fun _ => 1)]
    exact tsum_congr fun u => by simp [S, Set.indicator, hs, and_comm]
  have hsurv (u : Address) : MeasurableSet {ω | BirthSurvives 0 ω u} := by
    unfold BirthSurvives
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (MeasurableSet.const _).inter (MeasurableSet.iInter fun k =>
      MeasurableSet.iInter fun _ => measurableSet_le measurable_const (by unfold baWalk; fun_prop))
  have hmeas (n : ℕ) : Measurable (fun ω => levelCount (baSurvivors ω) n) := by
    simp_rw [hcount]
    exact Measurable.tsum fun u => Measurable.ite
      ((MeasurableSet.const _).inter (hsurv u)) measurable_const measurable_const
  have hseries (ω : BAField) :
      ∑' n, levelCount (baSurvivors ω) n = ⨆ n, birthCount n 0 ω := by
    rw [heq]
    simp_rw [hcount]
    rw [ENNReal.tsum_comm]
    apply tsum_congr
    intro u
    rw [tsum_eq_single u.length (fun n hn => by simp [Ne.symm hn])]
    simp
  refine ae_finite_of_summable_levelCount P baSurvivors ?_ hmeas ?_
  · intro ω u hu k hk
    refine ⟨fun j hj => hu.1 j (List.take_subset k u hj), fun i hi' => ?_⟩
    have hik : i ≤ k := by simpa [List.length_take_of_le hk] using hi'
    rw [List.take_take, min_eq_left hik]
    exact hu.2 i (Finset.mem_range.mpr (Nat.lt_succ_of_le (hik.trans hk)))
  · rw [← lintegral_tsum (fun n => (hmeas n).aemeasurable)]
    simp_rw [hseries]
    exact ne_top_of_le_ne_top (by simp [hc]) hbound

end PredatorPreyTrees.CriticalKilled
