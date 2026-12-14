/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PredatorPreyTrees.RateLaw

public import Mathlib.MeasureTheory.MeasurableSpace.NCard
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Corollary 2

1. Keep the iid potential offspring counts before pruning. Form the reproduction at each
   address from its count, its recovery clock, and the infection clocks at its children.
2. Identify the surviving set of this field with the ever-infected set on the pruned tree.
   The two conventions at the root give the same gate for a nonnegative delay.
3. Reindex the independent clocks and identify the law of the reproduction field. Push the
   common pathwise counts forward under the two laws.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory BGW.LocallyFinite BGW.BranchingRandomWalk
open scoped BigOperators Classical

namespace PredatorPreyTrees.Corollary2

/-- Potential offspring counts paired with the recovery and child infection clocks. -/
private def reproduction (f : Offspring) (c : Address → ℝ × ℝ) : ReproductionField :=
  fun u => (f u, fun j => (c u).1 - (c (u ++ [j + 1])).2)

/-- Appending a child adds its infection clock to the infection time. -/
private theorem infection_append (c : Address → ℝ × ℝ) (u : Address) (j : ℕ) :
    infectionWalk c (u ++ [j]) = infectionWalk c u + (c (u ++ [j])).2 := by
  unfold infectionWalk
  rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    rw [List.take_append_of_le_length (by simpa using Nat.succ_le_of_lt (Finset.mem_range.mp hk))]
  · rw [List.take_of_length_le (by simp)]

/-- The sum of recovery clocks before the last vertex gains the parent's clock
when a child is appended. -/
private theorem recovery_sum_append (c : Address → ℝ × ℝ) (u : Address) (j : ℕ) :
    (∑ k ∈ Finset.range (u ++ [j]).length, (c ((u ++ [j]).take k)).1) =
      (∑ k ∈ Finset.range u.length, (c (u.take k)).1) + (c u).1 := by
  rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    rw [List.take_append_of_le_length (Finset.mem_range.mp hk).le]
  · simp

/-- At each positive-labelled address, the position adds the recovery clocks before the
last vertex and subtracts the infection clocks. -/
private theorem position_eq (x : ℝ) (f : Offspring) (c : Address → ℝ × ℝ) (u : Address)
    (hu : ∀ j ∈ u, 1 ≤ j) :
    position x (reproduction f c) u =
      x + (∑ k ∈ Finset.range u.length, (c (u.take k)).1) - infectionWalk c u := by
  induction u using List.reverseRecOn with
  | nil => simp [infectionWalk]
  | append_singleton u j ih =>
    have hj : 1 ≤ j := hu j (by simp)
    rw [ChaseEscapeCTMCAux.position_append_singleton,
      ih (fun i hi => hu i (by simp [hi])), recovery_sum_append, infection_append]
    simp only [reproduction, Nat.sub_add_cancel hj]
    ring

/-- Every label along a present address is positive. -/
private theorem labels_pos {T : Tree} {u : Address} (hu : Present T u) :
    ∀ j ∈ u, 1 ≤ j := by
  induction u generalizing T with
  | nil => simp
  | cons i u ih =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hu.1
    · exact ih hu.2.2 j hj

/-- At every prefix of a present address, the position and the gap give the same gate. -/
private theorem gate_iff (x : ℝ) (hx : 0 ≤ x) (f : Offspring) (c : Address → ℝ × ℝ)
    (u : Address) (hu : ∀ j ∈ u, 1 ≤ j) :
    0 ≤ gapWalk x c u ↔ 0 ≤ position x (reproduction f c) u := by
  cases u using List.reverseRecOn with
  | nil => simp [gapWalk, infectionWalk, hx]
  | append_singleton u j =>
    rw [position_eq x f c _ hu]
    rw [recovery_sum_append]
    simp [gapWalk, recoveryWalk, Finset.sum_range_succ]

/-- Every vertex passing the gate is observed at an integer time after its recovery time. -/
private theorem everInfected_eq (T : Tree) (x : ℝ) (c : Address → ℝ × ℝ) :
    everInfected (couplingPath T x c) = {u | Present T u ∧ GapNonneg x c u} := by
  ext u
  change (∃ n : ℕ, couplingPath T x c n u = .I ∨ couplingPath T x c n u = .R) ↔ Present T u ∧ GapNonneg x c u
  constructor
  · rintro ⟨n, hn⟩
    by_contra h
    simp [couplingPath, h] at hn
  · intro h
    obtain ⟨n, hn⟩ := exists_nat_ge (recoveryWalk x c u)
    exact ⟨n, Or.inr (by simp [couplingPath, h, hn])⟩

/-- The coupled paths and the killed walk select the same vertices for every clock field. -/
private theorem everInfected_eq_survivors (x : ℝ) (hx : 0 ≤ x)
    (f : Offspring) (c : Address → ℝ × ℝ) :
    everInfected (couplingPath (prune f) x c) = survivors x (reproduction f c) := by
  rw [everInfected_eq]
  ext u
  change (Present (prune f) u ∧ GapNonneg x c u) ↔
    (Present (prune f) u ∧ ∀ k ∈ Finset.range (u.length + 1),
      0 ≤ position x (reproduction f c) (u.take k))
  apply and_congr_right
  intro hu
  exact forall₂_congr fun k _ => gate_iff x hx f c (u.take k)
    (fun j hj => labels_pos hu j (List.mem_of_mem_take hj))

/-- The surviving set depends measurably on the reproduction field. -/
private theorem measurable_survivors (x : ℝ) : Measurable (survivors x) := by
  rw [measurable_set_iff]
  intro u
  apply Measurable.and ((measurableSet_present u).mem.comp measurable_tree)
  exact Measurable.forall fun k => Measurable.imp measurable_const
    (measurable_const.le' (measurable_position x (u.take k)))

/-- The number of survivors in a fixed generation is measurable. -/
private theorem measurable_generationCard (n : ℕ) :
    Measurable (fun S : Set Address => {u ∈ S | u.length = n}.encard) := by
  apply measurable_encard.comp
  rw [measurable_set_iff]
  intro u
  exact (measurable_set_mem u).and measurable_const

/-- Measurable boxes generate the product sigma algebra on a countable index set. -/
private theorem generateFrom_boxes {ι D : Type*} [Countable ι] [MeasurableSpace D] :
    MeasurableSpace.generateFrom (Set.pi Set.univ ''
      Set.pi Set.univ (fun _ : ι => {s : Set D | MeasurableSet s})) = MeasurableSpace.pi := by
  apply le_antisymm
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨s, hs, rfl⟩
    exact MeasurableSet.univ_pi fun i => hs i (Set.mem_univ _)
  · rw [MeasurableSpace.pi_eq_generateFrom_projections]
    apply MeasurableSpace.generateFrom_mono
    rintro _ ⟨i, s, hs, rfl⟩
    rw [Set.eval_preimage]
    refine ⟨_, ?_, rfl⟩
    intro j _
    by_cases h : j = i
    · subst j
      simpa using hs
    · simp [Function.update_of_ne h]

/-- The box consisting of the whole space spans every finite measure on the field. -/
private def boxesSpanning {ι D : Type*} [MeasurableSpace D] (m : Measure (ι → D))
    [IsFiniteMeasure m] :
    m.FiniteSpanningSetsIn (Set.pi Set.univ ''
      Set.pi Set.univ (fun _ : ι => {s : Set D | MeasurableSet s})) :=
  { set := fun _ => Set.univ
    set_mem := fun _ => ⟨fun _ => Set.univ, by simp, by simp⟩
    finite := fun _ => measure_lt_top _ _
    spanning := Set.iUnion_const _ }

/-- Pairing the coordinates of two independent fields preserves their product law. -/
private theorem zip_law {ι A B : Type*} [Countable ι] [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ((Measure.infinitePi fun _ : ι => μ).prod (Measure.infinitePi fun _ : ι => ν)).map
        (fun p i => (p.1 i, p.2 i)) = Measure.infinitePi fun _ : ι => μ.prod ν := by
  let e : (ι → A × B) ≃ᵐ (ι → A) × (ι → B) :=
    { toFun := fun f => (fun i => (f i).1, fun i => (f i).2)
      invFun := fun p i => (p.1 i, p.2 i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      measurable_toFun := by
        change Measurable (fun f : ι → A × B => (fun i => (f i).1, fun i => (f i).2))
        fun_prop
      measurable_invFun := by
        change Measurable (fun (p : (ι → A) × (ι → B)) i => (p.1 i, p.2 i))
        fun_prop }
  change Measure.map e.symm _ = _
  symm
  apply e.map_apply_eq_iff_map_symm_apply_eq.mp
  symm
  refine Measure.prod_eq_generateFrom generateFrom_boxes generateFrom_boxes
    isPiSystem_pi isPiSystem_pi
    (boxesSpanning (Measure.infinitePi fun _ : ι => μ))
    (boxesSpanning (Measure.infinitePi fun _ : ι => ν)) ?_
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  have hs' (i : ι) : MeasurableSet (s i) := hs i (Set.mem_univ _)
  have ht' (i : ι) : MeasurableSet (t i) := ht i (Set.mem_univ _)
  have he : e ⁻¹' (Set.univ.pi s ×ˢ Set.univ.pi t) =
      Set.univ.pi (fun i => s i ×ˢ t i) := by
    ext f
    simp [e, forall_and]
  rw [Measure.map_apply e.measurable ((MeasurableSet.univ_pi hs').prod
    (MeasurableSet.univ_pi ht')), he, Measure.infinitePi_pi_univ _ (fun i => (hs' i).prod (ht' i)),
    Measure.infinitePi_pi_univ _ hs', Measure.infinitePi_pi_univ _ ht']
  simp_rw [Measure.prod_prod]
  have hs₁ (i : ι) : μ (s i) ≤ 1 := prob_le_one
  have ht₁ (i : ι) : ν (t i) ≤ 1 := prob_le_one
  rw [ENNReal.tprod_eq_iInf_prod (fun i => (mul_le_mul' (hs₁ i) (ht₁ i)).trans_eq (one_mul 1)),
    ENNReal.tprod_eq_iInf_prod hs₁, ENNReal.tprod_eq_iInf_prod ht₁]
  simp only [Finset.prod_mul_distrib]
  symm
  apply ENNReal.iInf_mul_iInf ⟨∅, by simp⟩ ⟨∅, by simp⟩
  intro i j
  exact ⟨i ∪ j, mul_le_mul'
    (Finset.prod_anti_set_of_le_one hs₁ Finset.subset_union_left)
    (Finset.prod_anti_set_of_le_one ht₁ Finset.subset_union_right)⟩

/-- Each potential child's infection clock is used in exactly one parent block. -/
private theorem child_index_injective :
    Function.Injective (fun p : Address × ℕ => p.1 ++ [p.2 + 1]) := by
  intro p q h
  have hlen : p.1.length = q.1.length := by
    simpa using congrArg List.length h
  obtain ⟨hu, hj⟩ := List.append_inj h hlen
  exact Prod.ext hu (by simpa using hj)

/-- Grouping the infection clocks by parent gives independent sequences of child clocks. -/
private theorem infection_blocks_law (ξ : Measure ℝ) [IsProbabilityMeasure ξ] :
    (Measure.infinitePi fun _ : Address => ξ).map
      (fun c u j => c (u ++ [j + 1])) =
      Measure.infinitePi fun _ : Address => Measure.infinitePi fun _ : ℕ => ξ := by
  let g : (Address → ℝ) → (Address × ℕ → ℝ) := fun c p => c (p.1 ++ [p.2 + 1])
  let e := MeasurableEquiv.curry Address ℕ ℝ
  change (Measure.infinitePi _).map (e ∘ g) = _
  rw [← Measure.map_map e.measurable (Measurable.of_eval fun _ => measurable_pi_apply _)]
  rw [Measure.map_infinitePi_infinitePi_of_inj child_index_injective]
  exact Measure.infinitePi_map_curry (fun (_ : Address) (_ : ℕ) => ξ)

/-- The map from the independent offspring and clock fields to reproductions is measurable. -/
private theorem measurable_reproduction :
    Measurable (fun p : Offspring × (Address → ℝ × ℝ) => reproduction p.1 p.2) := by
  unfold reproduction
  fun_prop

/-- The same reproduction field built from separate recovery and infection fields. -/
private def separateReproduction (p : (Offspring × (Address → ℝ)) × (Address → ℝ)) :
    ReproductionField :=
  fun u => (p.1.1 u, fun j => p.1.2 u - p.2 (u ++ [j + 1]))

/-- Independent offspring, recovery, and infection fields produce iid shared-shift litters. -/
private theorem separateReproduction_law (ν : Measure ℕ) (η ξ : Measure ℝ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure η] [IsProbabilityMeasure ξ] :
    (((offspringFieldLaw ν).prod (Measure.infinitePi fun _ : Address => η)).prod
      (Measure.infinitePi fun _ : Address => ξ)).map separateReproduction =
      fieldLaw (sharedShiftLaw ν η ξ) := by
  let z : Offspring × (Address → ℝ) → (Address → ℕ × ℝ) :=
    fun p u => (p.1 u, p.2 u)
  let b : (Address → ℝ) → (Address → ℕ → ℝ) := fun c u j => c (u ++ [j + 1])
  let w : (Address → ℕ × ℝ) × (Address → ℕ → ℝ) → (Address → (ℕ × ℝ) × (ℕ → ℝ)) :=
    fun p u => (p.1 u, p.2 u)
  let H : (ℕ × ℝ) × (ℕ → ℝ) → Reproduction := fun p => (p.1.1, fun j => p.1.2 - p.2 j)
  let h : (Address → (ℕ × ℝ) × (ℕ → ℝ)) → ReproductionField := fun p u => H (p u)
  have hz : Measurable z := by dsimp [z]; fun_prop
  have hb : Measurable b := by dsimp [b]; fun_prop
  have hw : Measurable w := by dsimp [w]; fun_prop
  have hH : Measurable H := by dsimp [H]; fun_prop
  have hh : Measurable h := Measurable.of_eval fun u => hH.comp (measurable_pi_apply u)
  change Measure.map (h ∘ w ∘ Prod.map z b) _ = _
  rw [← Measure.map_map hh (hw.comp (hz.prodMap hb)), ← Measure.map_map hw (hz.prodMap hb),
    ← Measure.map_prod_map _ _ hz hb]
  rw [show ((offspringFieldLaw ν).prod (Measure.infinitePi fun _ : Address => η)).map z =
      Measure.infinitePi fun _ : Address => ν.prod η from zip_law ν η,
    show (Measure.infinitePi fun _ : Address => ξ).map b = _ from infection_blocks_law ξ]
  rw [show ((Measure.infinitePi fun _ : Address => ν.prod η).prod
      (Measure.infinitePi fun _ : Address => Measure.infinitePi fun _ : ℕ => ξ)).map w =
      Measure.infinitePi (fun _ : Address => (ν.prod η).prod
        (Measure.infinitePi fun _ : ℕ => ξ)) from zip_law _ _]
  exact Measure.infinitePi_map_pi _ (fun _ => hH)

/-- Pairing the recovery and infection clocks at each address gives the public clock-field law. -/
private theorem reproduction_law (ν : Measure ℕ) [IsProbabilityMeasure ν] (lam : ℝ)
    (hlam : 0 < lam) :
    ((offspringFieldLaw ν).prod (clockLaw lam)).map
      (fun p => reproduction p.1 p.2) = fieldLaw (PredatorPreyTrees.chaseEscapeReproductionLaw ν lam) := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let E := Measure.infinitePi fun _ : Address => expMeasure 1
  let I := Measure.infinitePi fun _ : Address => expMeasure lam
  let z : (Address → ℝ) × (Address → ℝ) → (Address → ℝ × ℝ) :=
    fun p u => (p.1 u, p.2 u)
  have hz : Measurable z := by dsimp [z]; fun_prop
  have hc : clockLaw lam = (E.prod I).map z := by
    unfold clockLaw chaseEscapeClockFieldLaw
    rw [dite_eq_left hlam]
    exact (zip_law (expMeasure 1) (expMeasure lam)).symm
  have hr : PredatorPreyTrees.chaseEscapeReproductionLaw ν lam =
      sharedShiftLaw ν (expMeasure 1) (expMeasure lam) :=
    dite_eq_left hlam
  have hp := Measure.map_prod_map (offspringFieldLaw ν) (E.prod I) measurable_id hz
  rw [Measure.map_id, ← hc] at hp
  rw [hp, Measure.map_map measurable_reproduction (measurable_id.prodMap hz),
    ← (measurePreserving_prodAssoc (offspringFieldLaw ν) E I).map_eq,
    Measure.map_map (measurable_reproduction.comp (measurable_id.prodMap hz))
      MeasurableEquiv.prodAssoc.measurable]
  change (((offspringFieldLaw ν).prod E).prod I).map separateReproduction =
    Measure.infinitePi (fun _ : Address => PredatorPreyTrees.chaseEscapeReproductionLaw ν lam)
  rw [hr]
  exact separateReproduction_law ν (expMeasure 1) (expMeasure lam)

/-- A measurable observation of the common vertex set has the same law in both models. -/
private theorem observation_law (ν : Measure ℕ) [IsProbabilityMeasure ν] (lam : ℝ)
    (hlam : 0 < lam) (x : ℝ) (hx : 0 ≤ x) (g : Set Address → ℕ∞) (hg : Measurable g)
    (s : Set ℕ∞) :
    ((bienaymeLaw ν).prod (clockLaw lam))
      {p | g (everInfected (couplingPath p.1 x p.2)) ∈ s} =
    fieldLaw (PredatorPreyTrees.chaseEscapeReproductionLaw ν lam)
      {ω | g (survivors x ω) ∈ s} := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let _ : IsProbabilityMeasure (clockLaw lam) := by
    unfold clockLaw chaseEscapeClockFieldLaw
    rw [dite_eq_left hlam]
    infer_instance
  let P := (offspringFieldLaw ν).prod (clockLaw lam)
  let a : Offspring × (Address → ℝ × ℝ) → Tree × (Address → ℝ × ℝ) :=
    Prod.map prune id
  let F : Offspring × (Address → ℝ × ℝ) → ReproductionField :=
    fun p => reproduction p.1 p.2
  let B : Set ReproductionField := {ω | g (survivors x ω) ∈ s}
  let C : Set (Tree × (Address → ℝ × ℝ)) := {p | g (everInfected (couplingPath p.1 x p.2)) ∈ s}
  have hB : MeasurableSet B := (hg.comp (measurable_survivors x)) MeasurableSet.of_discrete
  have hC : MeasurableSet C := by
    have hm : Measurable (fun p : Tree × (Address → ℝ × ℝ) => reproduction p.1.val p.2) :=
      measurable_reproduction.comp (measurable_subtype_coe.prodMap measurable_id)
    suffices C = (fun p => reproduction p.1.val p.2) ⁻¹' B by rw [this]; exact hm hB
    ext p
    have he := everInfected_eq_survivors x hx p.1.val p.2
    rw [prune_val] at he
    change g (everInfected (couplingPath p.1 x p.2)) ∈ s ↔
      g (survivors x (reproduction p.1.val p.2)) ∈ s
    rw [he]
  have ha : P.map a = (bienaymeLaw ν).prod (clockLaw lam) := by
    unfold P a bienaymeLaw
    rw [← Measure.map_prod_map _ _ measurable_prune measurable_id, Measure.map_id]
  have hpre : a ⁻¹' C = F ⁻¹' B := by
    ext p
    change g (everInfected (couplingPath (prune p.1) x p.2)) ∈ s ↔
      g (survivors x (reproduction p.1 p.2)) ∈ s
    rw [everInfected_eq_survivors x hx]
  change ((bienaymeLaw ν).prod (clockLaw lam)) C =
    fieldLaw (PredatorPreyTrees.chaseEscapeReproductionLaw ν lam) B
  rw [← ha, ← reproduction_law ν lam hlam,
    Measure.map_apply (measurable_prune.prodMap measurable_id) hC,
    Measure.map_apply measurable_reproduction hB, hpre]

/-- Corollary 2 for the clock coupling on an arbitrary Galton–Watson tree. -/
theorem count_laws (ν : Measure ℕ) [IsProbabilityMeasure ν] (lam : ℝ) (hlam : 0 < lam)
    (x : ℝ) (hx : 0 ≤ x) :
    (∀ (n : ℕ) (s : Set ℕ∞),
      ((bienaymeLaw ν).prod (clockLaw lam))
          {p | generationInfectedCount (couplingPath p.1 x p.2) n ∈ s} =
        fieldLaw (PredatorPreyTrees.chaseEscapeReproductionLaw ν lam)
          {ω | survivorCount x ω n ∈ s}) ∧
    ∀ s : Set ℕ∞,
      ((bienaymeLaw ν).prod (clockLaw lam)) {p | infectedCount (couplingPath p.1 x p.2) ∈ s} =
        fieldLaw (PredatorPreyTrees.chaseEscapeReproductionLaw ν lam) {ω | killedProgeny x ω ∈ s} := by
  exact ⟨fun n s => observation_law ν lam hlam x hx _ (measurable_generationCard n) s,
    fun s => observation_law ν lam hlam x hx Set.encard measurable_encard s⟩

end PredatorPreyTrees.Corollary2
