/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PredatorPreyTrees.Proofs.Theorem5Survival
public import BGW.BranchingRandomWalk.SubcriticalChaseEscapeAuxCore
public import Mathlib.Probability.Independence.InfinitePi

/-!
The joint law of the ancestral recovery vector and the boundary branch clocks.
The scalar clock blocks generalize the binary construction in BGW's
`ChaseEscapeAuxClock` and `ChaseEscapeAuxFiniteSet`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped Classical ENNReal BigOperators

namespace PredatorPreyTrees.Theorem5

open BGW.LocallyFinite BGW.BranchingRandomWalk

/-- Read a single scalar clock from the pair at an address. -/
private def clockScalar (c : Address → ℝ × ℝ) (p : Address × Fin 2) : ℝ :=
  ![(c p.1).1, (c p.1).2] p.2

/-- Each scalar clock is a measurable evaluation. -/
private theorem clockScalar_measurable : Measurable clockScalar := by
  let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have h : Measurable (fun c : Address → ℝ × ℝ =>
      (fun u => ![(c u).1, (c u).2])) := by
    exact Measurable.of_eval fun u => e.symm.measurable.comp (measurable_pi_apply u)
  exact (MeasurableEquiv.curry Address (Fin 2) ℝ).symm.measurable.comp h

/-- Flattening clock pairs gives the product law of individual clocks. -/
private theorem clockScalar_law (η ξ : Measure ℝ)
    [IsProbabilityMeasure η] [IsProbabilityMeasure ξ] :
    (Measure.infinitePi fun _ : Address => η.prod ξ).map clockScalar =
      Measure.infinitePi fun p : Address × Fin 2 => (![η, ξ] : Fin 2 → Measure ℝ) p.2 := by
  let _ : ∀ j : Fin 2, IsProbabilityMeasure (![η, ξ] j) := fun j => by
    fin_cases j <;> simp <;> infer_instance
  let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have hfin : (η.prod ξ).map e.symm = Measure.pi ![η, ξ] := by
    have hp := measurePreserving_finTwoArrow_vec η ξ
    rw [← hp.map_eq, Measure.map_map e.symm.measurable e.measurable]
    simp only [Function.comp_def, e.symm_apply_apply]
    exact Measure.map_id
  have hsplit :
      (Measure.infinitePi fun _ : Address => η.prod ξ).map
          (fun c u => ![(c u).1, (c u).2]) =
        Measure.infinitePi fun _ : Address => Measure.pi ![η, ξ] := by
    change (Measure.infinitePi fun _ : Address => η.prod ξ).map
      (fun c u => e.symm (c u)) = _
    rw [Measure.infinitePi_map_pi]
    · congr 1
      funext u
      exact hfin
    · intro u
      exact e.symm.measurable
  have hflat : Measurable (fun c : Address → ℝ × ℝ =>
      (fun u => ![(c u).1, (c u).2])) := by
    exact Measurable.of_eval fun u => e.symm.measurable.comp (measurable_pi_apply u)
  calc
    (Measure.infinitePi fun _ : Address => η.prod ξ).map clockScalar =
        ((Measure.infinitePi fun _ : Address => η.prod ξ).map
          (fun c u => ![(c u).1, (c u).2])).map
            (MeasurableEquiv.curry Address (Fin 2) ℝ).symm := by
      rw [Measure.map_map (MeasurableEquiv.curry Address (Fin 2) ℝ).symm.measurable hflat]
      rfl
    _ = (Measure.infinitePi fun _ : Address => Measure.pi ![η, ξ]).map
        (MeasurableEquiv.curry Address (Fin 2) ℝ).symm := by rw [hsplit]
    _ = Measure.infinitePi fun p : Address × Fin 2 => (![η, ξ] : Fin 2 → Measure ℝ) p.2 := by
      have hinner (u : Address) : Measure.pi (![η, ξ] : Fin 2 → Measure ℝ) =
          Measure.infinitePi (fun j : Fin 2 => (![η, ξ] : Fin 2 → Measure ℝ) j) :=
        (Measure.infinitePi_eq_pi
          (μ := fun j : Fin 2 => (![η, ξ] : Fin 2 → Measure ℝ) j)).symm
      rw [show (fun _ : Address => Measure.pi (![η, ξ] : Fin 2 → Measure ℝ)) =
        (fun _ : Address => Measure.infinitePi
          (fun j : Fin 2 => (![η, ξ] : Fin 2 → Measure ℝ) j)) from funext hinner]
      exact Measure.infinitePi_map_curry_symm
        (fun _ : Address => fun j : Fin 2 => (![η, ξ] : Fin 2 → Measure ℝ) j)

/-- Split a product into independent blocks with arbitrary coordinate laws. -/
private theorem infinitePi_sum_map_prod_family {ι κ : Type*} (μ : ι ⊕ κ → Measure ℝ)
    [∀ s, IsProbabilityMeasure (μ s)] :
    (Measure.infinitePi μ).map (MeasurableEquiv.sumPiEquivProdPi fun _ : ι ⊕ κ => ℝ) =
      (Measure.infinitePi fun i : ι => μ (Sum.inl i)).prod
        (Measure.infinitePi fun j : κ => μ (Sum.inr j)) := by
  let N : Measure (ι ⊕ κ → ℝ) := Measure.infinitePi μ
  let L : (ι ⊕ κ → ℝ) → (ι → ℝ) := fun x i => x (Sum.inl i)
  let R : (ι ⊕ κ → ℝ) → (κ → ℝ) := fun x j => x (Sum.inr j)
  have hi : iIndepFun (fun (s : ι ⊕ κ) (x : ι ⊕ κ → ℝ) => x s) N :=
    iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  have hdis : Disjoint (Set.range (Sum.inl : ι → ι ⊕ κ))
      (Set.range (Sum.inr : κ → ι ⊕ κ)) := Set.isCompl_range_inl_range_inr.disjoint
  have hs := hi.indepFun_set _ _ hdis (fun _ => measurable_pi_apply _)
  let gL : ((i : Set.range (Sum.inl : ι → ι ⊕ κ)) → ℝ) → (ι → ℝ) :=
    fun x i => x ⟨Sum.inl i, Set.mem_range_self i⟩
  let gR : ((j : Set.range (Sum.inr : κ → ι ⊕ κ)) → ℝ) → (κ → ℝ) :=
    fun x j => x ⟨Sum.inr j, Set.mem_range_self j⟩
  have hgL : Measurable gL := Measurable.of_eval fun i => measurable_pi_apply _
  have hgR : Measurable gR := Measurable.of_eval fun j => measurable_pi_apply _
  have hLR : IndepFun L R N := hs.comp hgL hgR
  have hL : N.map L = Measure.infinitePi fun i : ι => μ (Sum.inl i) :=
    Measure.map_infinitePi_infinitePi_of_inj Sum.inl_injective
  have hR : N.map R = Measure.infinitePi fun j : κ => μ (Sum.inr j) :=
    Measure.map_infinitePi_infinitePi_of_inj Sum.inr_injective
  have H := hLR.map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)
  rw [hL, hR] at H
  exact H

/-- Injective selection of scalar clocks gives a product over the selected coordinates. -/
private theorem clockBlock_law {ι : Type*} {κ : ι → Type*}
    (coord : (u : ι) → κ u → Address × Fin 2)
    (hinj : Function.Injective fun q : (u : ι) × κ u => coord q.1 q.2)
    (η ξ : Measure ℝ) [IsProbabilityMeasure η] [IsProbabilityMeasure ξ] :
    (Measure.infinitePi fun _ : Address => η.prod ξ).map
        (fun c u j => clockScalar c (coord u j)) =
      Measure.infinitePi fun u => Measure.infinitePi fun j : κ u =>
        (![η, ξ] : Fin 2 → Measure ℝ) (coord u j).2 := by
  let _ : ∀ j : Fin 2, IsProbabilityMeasure (![η, ξ] j) := fun j => by
    fin_cases j <;> simp <;> infer_instance
  let e := MeasurableEquiv.piCurry (fun u : ι => fun _ : κ u => ℝ)
  let r : ((Address × Fin 2 → ℝ) → ((u : ι) × κ u → ℝ)) :=
    fun c p => c (coord p.1 p.2)
  have hr : Measurable r := by
    apply Measurable.of_eval
    intro p
    exact measurable_pi_apply (coord p.1 p.2)
  have hcomp : (fun c u j => clockScalar c (coord u j)) = e ∘ r ∘ clockScalar := rfl
  calc
    (Measure.infinitePi fun _ : Address => η.prod ξ).map
        (fun c u j => clockScalar c (coord u j)) =
        (((Measure.infinitePi fun _ : Address => η.prod ξ).map clockScalar).map r).map e := by
      rw [hcomp, ← Measure.map_map e.measurable (hr.comp clockScalar_measurable),
        ← Measure.map_map hr clockScalar_measurable]
    _ = ((Measure.infinitePi fun p : Address × Fin 2 =>
        (![η, ξ] : Fin 2 → Measure ℝ) p.2).map r).map e := by rw [clockScalar_law η ξ]
    _ = (Measure.infinitePi fun p : (u : ι) × κ u =>
        (![η, ξ] : Fin 2 → Measure ℝ) (coord p.1 p.2).2).map e := by
      rw [Measure.map_infinitePi_infinitePi_of_inj hinj]
    _ = Measure.infinitePi fun u => Measure.infinitePi fun j : κ u =>
        (![η, ξ] : Fin 2 → Measure ℝ) (coord u j).2 :=
      Measure.infinitePi_map_piCurry
        (μ := fun u j => (![η, ξ] : Fin 2 → Measure ℝ) (coord u j).2)

/-- A deterministic litter has no randomness in its size. -/
private theorem chaseEscape_sharedShift_drop_dirac (d : ℕ) (η ξ : Measure ℝ)
    [IsProbabilityMeasure η] [IsProbabilityMeasure ξ] :
    sharedShiftLaw (Measure.dirac d) η ξ =
      (η.prod (Measure.infinitePi fun _ : ℕ => ξ)).map
        (fun p => (d, fun j => p.1 - p.2 j)) := by
  let N : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => ξ
  let H₀ : ((ℕ × ℝ) × (ℕ → ℝ)) → Reproduction :=
    fun p => (p.1.1, fun j => p.1.2 - p.2 j)
  let H₁ : (ℝ × (ℕ → ℝ)) → Reproduction := fun p => (d, fun j => p.1 - p.2 j)
  change (((Measure.dirac d).prod η).prod N).map H₀ = (η.prod N).map H₁
  calc
    (((Measure.dirac d).prod η).prod N).map H₀ =
        (((η.map (Prod.mk d)).prod N)).map H₀ := by rw [Measure.dirac_prod]
    _ = (((η.map (Prod.mk d)).prod (N.map id))).map H₀ := by rw [Measure.map_id]
    _ = (((η.prod N).map (Prod.map (Prod.mk d) id))).map H₀ := by
      rw [Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
    _ = (η.prod N).map H₁ := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl

/-- The shared recovery and child clocks produce the shared-shift law. -/
private theorem chaseEscapeClockBlock_sharedShiftLaw (d : ℕ) (η ξ : Measure ℝ)
    [IsProbabilityMeasure η] [IsProbabilityMeasure ξ] :
    (Measure.infinitePi fun j : Unit ⊕ ℕ =>
        Sum.elim (fun _ => η) (fun _ => ξ) j).map
        (fun f => (d, fun j => f (Sum.inl ()) - f (Sum.inr j))) =
      sharedShiftLaw (Measure.dirac d) η ξ := by
  let E : Measure (Unit → ℝ) := Measure.infinitePi fun _ : Unit => η
  let N : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => ξ
  let e : (Unit → ℝ) → ℝ := fun f => f ()
  let S := MeasurableEquiv.sumPiEquivProdPi fun _ : Unit ⊕ ℕ => ℝ
  let H : ((Unit → ℝ) × (ℕ → ℝ)) → Reproduction :=
    fun p => (d, fun j => p.1 () - p.2 j)
  have he : Measurable e := measurable_pi_apply ()
  have hE : E.map e = η := by
    exact (measurePreserving_eval_infinitePi (fun _ : Unit => η) ()).map_eq
  have hprod : (E.prod N).map (Prod.map e id) = η.prod N := by
    have hp := Measure.map_prod_map E N he measurable_id
    rw [hE, Measure.map_id] at hp
    exact hp.symm
  rw [chaseEscape_sharedShift_drop_dirac d η ξ]
  calc
    (Measure.infinitePi fun j : Unit ⊕ ℕ =>
        Sum.elim (fun _ => η) (fun _ => ξ) j).map
        (fun f => (d, fun j => f (Sum.inl ()) - f (Sum.inr j))) =
        ((Measure.infinitePi fun j : Unit ⊕ ℕ =>
          Sum.elim (fun _ => η) (fun _ => ξ) j).map S).map H := by
      rw [Measure.map_map (by fun_prop) S.measurable]
      rfl
    _ = (E.prod N).map H := by
      let μ : Unit ⊕ ℕ → Measure ℝ := Sum.elim (fun _ => η) (fun _ => ξ)
      let _ : ∀ s, IsProbabilityMeasure (μ s) := fun s => by
        cases s <;> simp [μ] <;> infer_instance
      change ((Measure.infinitePi μ).map S).map H = _
      rw [infinitePi_sum_map_prod_family μ]
      rfl
    _ = ((E.prod N).map (Prod.map e id)).map
        (fun p => (d, fun j => p.1 - p.2 j)) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    _ = (η.prod N).map (fun p => (d, fun j => p.1 - p.2 j)) := by rw [hprod]

/-- The boundary infection clock and the descendant reproduction clocks. -/
private abbrev BranchIndex := Unit ⊕ ((_ : Address) × (Unit ⊕ ℕ))

/-- Index a branch clock by its address and by clock type. -/
private def branchCoordinate (b : Address) (j : BranchIndex) : Address × Fin 2 :=
  match j with
  | Sum.inl _ => (b, 1)
  | Sum.inr ⟨v, Sum.inl _⟩ => (b ++ v, 0)
  | Sum.inr ⟨v, Sum.inr k⟩ => (b ++ v ++ [k + 1], 1)

/-- Clock coordinates of disjoint branches are distinct. -/
private theorem branchCoordinate_injective {B : Type*} (root : B → Address)
    (hroot : ∀ b b' (v v' : Address), root b ++ v = root b' ++ v' → b = b') :
    Function.Injective fun q : (_ : B) × BranchIndex => branchCoordinate (root q.1) q.2 := by
  rintro ⟨b, j⟩ ⟨b', j'⟩ heq
  have haddr := congrArg Prod.fst heq
  cases j with
  | inl u =>
    cases u
    cases j' with
    | inl u' =>
      cases u'
      have hb : b = b' := by
        apply hroot b b' [] []
        simpa [branchCoordinate] using haddr
      subst b'
      rfl
    | inr p =>
      rcases p with ⟨v', j'⟩
      cases j' with
      | inl u' => simp [branchCoordinate] at heq
      | inr k' =>
        have hb := hroot b b' [] (v' ++ [k' + 1]) (by
          simpa [branchCoordinate, List.append_assoc] using haddr)
        subst b'
        simp [branchCoordinate] at haddr
  | inr p =>
    rcases p with ⟨v, j⟩
    cases j with
    | inl u =>
      cases u
      cases j' with
      | inl u' => simp [branchCoordinate] at heq
      | inr p' =>
        rcases p' with ⟨v', j'⟩
        cases j' with
        | inl u' =>
          cases u'
          have hb := hroot b b' v v' (by simpa [branchCoordinate] using haddr)
          subst b'
          have hv : v = v' := by
            apply List.append_right_injective (root b)
            simpa [branchCoordinate] using haddr
          subst v'
          rfl
        | inr k' => simp [branchCoordinate] at heq
    | inr k =>
      cases j' with
      | inl u' =>
        cases u'
        have hb := hroot b b' (v ++ [k + 1]) [] (by
          simpa [branchCoordinate, List.append_assoc] using haddr)
        subst b'
        simp [branchCoordinate] at haddr
      | inr p' =>
        rcases p' with ⟨v', j'⟩
        cases j' with
        | inl u' => simp [branchCoordinate] at heq
        | inr k' =>
          have hb := hroot b b' (v ++ [k + 1]) (v' ++ [k' + 1]) (by
            simpa [branchCoordinate, List.append_assoc] using haddr)
          subst b'
          have hvv : v ++ [k + 1] = v' ++ [k' + 1] := by
            apply List.append_right_injective (root b)
            simpa [branchCoordinate, List.append_assoc] using haddr
          have hv : v = v' := by
            have hd := congrArg List.dropLast hvv
            simpa using hd
          subst v'
          have hk : k = k' := by
            have hs := List.append_right_injective v hvv
            simp at hs
            omega
          subst k'
          rfl

/-- A field of independent reproduction blocks has the reproduction product law. -/
private theorem scalarReproductionLaw (d : ℕ) (η ξ : Measure ℝ)
    [IsProbabilityMeasure η] [IsProbabilityMeasure ξ] :
    (Measure.infinitePi fun p : (_ : Address) × (Unit ⊕ ℕ) =>
        Sum.elim (fun _ => η) (fun _ => ξ) p.2).map
        (fun b v => (d, fun j => b ⟨v, Sum.inl ()⟩ - b ⟨v, Sum.inr j⟩)) =
      fieldLaw (sharedShiftLaw (Measure.dirac d) η ξ) := by
  let _ : ∀ j : Unit ⊕ ℕ, IsProbabilityMeasure (Sum.elim (fun _ => η) (fun _ => ξ) j) :=
    fun j => by cases j <;> simp <;> infer_instance
  let P : Measure ((v : Address) → (Unit ⊕ ℕ) → ℝ) := Measure.infinitePi fun v =>
    Measure.infinitePi fun j : Unit ⊕ ℕ => Sum.elim (fun _ => η) (fun _ => ξ) j
  let H : (Unit ⊕ ℕ → ℝ) → Reproduction :=
    fun f => (d, fun j => f (Sum.inl ()) - f (Sum.inr j))
  have hcurry := Measure.infinitePi_map_piCurry
    (μ := fun v : Address => fun j : Unit ⊕ ℕ => Sum.elim (fun _ => η) (fun _ => ξ) j)
  calc
    _ = (P.map (fun b v => H (b v))) := by
      dsimp [P]
      rw [← hcurry, Measure.map_map (by fun_prop) (MeasurableEquiv.piCurry _).measurable]
      simp only [Function.comp_def, H, MeasurableEquiv.coe_piCurry, Sigma.curry]
    _ = Measure.infinitePi fun v : Address => sharedShiftLaw (Measure.dirac d) η ξ := by
      dsimp [P]
      rw [Measure.infinitePi_map_pi
        (μ := fun v : Address => Measure.infinitePi fun j : Unit ⊕ ℕ =>
          Sum.elim (fun _ => η) (fun _ => ξ) j)
        (f := fun _ : Address => H) (fun v => by dsimp [H]; fun_prop)]
      congr 1
      funext v
      exact chaseEscapeClockBlock_sharedShiftLaw d η ξ
    _ = fieldLaw (sharedShiftLaw (Measure.dirac d) η ξ) := rfl

/-- The boundary infection clock is independent of the descendant reproduction field. -/
private theorem oneBranchLaw (d : ℕ) (η ξ : Measure ℝ) (b : Address)
    [IsProbabilityMeasure η] [IsProbabilityMeasure ξ] :
    (Measure.infinitePi fun j : BranchIndex =>
        (![η, ξ] : Fin 2 → Measure ℝ) (branchCoordinate b j).2).map
        (fun b => (b (Sum.inl ()), fun v =>
          (d, fun j => b (Sum.inr ⟨v, Sum.inl ()⟩) - b (Sum.inr ⟨v, Sum.inr j⟩)))) =
      ξ.prod (fieldLaw (sharedShiftLaw (Measure.dirac d) η ξ)) := by
  let _ : ∀ p : (_ : Address) × (Unit ⊕ ℕ),
      IsProbabilityMeasure (Sum.elim (fun _ => η) (fun _ => ξ) p.2) :=
    fun p => by cases p.2 <;> simp <;> infer_instance
  let μ : BranchIndex → Measure ℝ := fun j =>
    (![η, ξ] : Fin 2 → Measure ℝ) (branchCoordinate b j).2
  let Q := Measure.infinitePi fun p : (_ : Address) × (Unit ⊕ ℕ) =>
    Sum.elim (fun _ => η) (fun _ => ξ) p.2
  let G : (((_ : Address) × (Unit ⊕ ℕ)) → ℝ) → ReproductionField := fun b v =>
    (d, fun j => b ⟨v, Sum.inl ()⟩ - b ⟨v, Sum.inr j⟩)
  let _ : ∀ j : BranchIndex, IsProbabilityMeasure (μ j) := by
    intro j
    rcases j with _ | ⟨v, j⟩
    · simp [μ, branchCoordinate]
      infer_instance
    · cases j with
      | inl _ => simp [μ, branchCoordinate]; infer_instance
      | inr _ => simp [μ, branchCoordinate]; infer_instance
  let _ : IsProbabilityMeasure Q := by
    dsimp [Q]
    infer_instance
  have hs := infinitePi_sum_map_prod_family μ
  have heval : (Measure.infinitePi fun _ : Unit => ξ).map (fun f => f ()) = ξ :=
    (measurePreserving_eval_infinitePi (fun _ : Unit => ξ) ()).map_eq
  change (Measure.infinitePi μ).map (fun b => (b (Sum.inl ()), fun v =>
    (d, fun j => b (Sum.inr ⟨v, Sum.inl ()⟩) - b (Sum.inr ⟨v, Sum.inr j⟩)))) = _
  dsimp only [μ] at hs
  have hright : (fun j : (_ : Address) × (Unit ⊕ ℕ) =>
      (![η, ξ] : Fin 2 → Measure ℝ) (branchCoordinate b (Sum.inr j)).2) =
      (fun p => Sum.elim (fun _ => η) (fun _ => ξ) p.2) := by
    funext p
    rcases p with ⟨v, j⟩
    cases j <;> rfl
  rw [hright] at hs
  calc
    _ = (((Measure.infinitePi μ).map
        (MeasurableEquiv.sumPiEquivProdPi fun _ : BranchIndex => ℝ)).map
          (Prod.map (fun f : Unit → ℝ => f ()) G)) := by
      exact (Measure.map_map (μ := Measure.infinitePi μ)
        (f := MeasurableEquiv.sumPiEquivProdPi fun _ : BranchIndex => ℝ)
        (g := Prod.map (fun f : Unit → ℝ => f ()) G) (by fun_prop)
          (MeasurableEquiv.sumPiEquivProdPi _).measurable).symm
    _ = (((Measure.infinitePi fun _ : Unit => ξ).prod Q).map
        (Prod.map (fun f : Unit → ℝ => f ()) G)) := by
      simpa [Q, μ, branchCoordinate, Sum.elim] using
        congrArg (fun m => m.map (Prod.map (fun f : Unit → ℝ => f ()) G)) hs
    _ = ((Measure.infinitePi fun _ : Unit => ξ).map (fun f => f ())).prod
        (Q.map G) := (Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)).symm
    _ = ξ.prod (fieldLaw (sharedShiftLaw (Measure.dirac d) η ξ)) := by
      rw [heval, scalarReproductionLaw d η ξ]

/-- Disjoint branches have independent fields and boundary infection clocks. -/
private theorem branchLaw (d : ℕ) {B : Type*} [Fintype B] (root : B → Address)
    (hroot : ∀ b b' (v v' : Address), root b ++ v = root b' ++ v' → b = b')
    (η ξ : Measure ℝ) [IsProbabilityMeasure η] [IsProbabilityMeasure ξ] :
    (Measure.infinitePi fun _ : Address => η.prod ξ).map
        (fun c b => ((c (root b)).2, fun v =>
          (fun w => (d, fun j => (c w).1 - (c (w ++ [j + 1])).2)) (root b ++ v))) =
      Measure.pi fun _ : B => ξ.prod (fieldLaw (sharedShiftLaw (Measure.dirac d) η ξ)) := by
  let coord : B → BranchIndex → Address × Fin 2 := fun b j => branchCoordinate (root b) j
  let H : ((b : B) → BranchIndex → ℝ) → (B → ℝ × ReproductionField) := fun x b =>
    (x b (Sum.inl ()), fun v =>
      (d, fun j => x b (Sum.inr ⟨v, Sum.inl ()⟩) - x b (Sum.inr ⟨v, Sum.inr j⟩)))
  let _ : ∀ j : Fin 2, IsProbabilityMeasure ((![η, ξ] : Fin 2 → Measure ℝ) j) :=
    fun j => by fin_cases j <;> simp <;> infer_instance
  have hinj : Function.Injective fun q : (b : B) × BranchIndex => coord q.1 q.2 := by
    simpa [coord] using branchCoordinate_injective root hroot
  have hblock := clockBlock_law coord hinj η ξ
  have hsrc : Measurable (fun c : Address → ℝ × ℝ =>
      (fun b j => clockScalar c (coord b j))) := by
    apply Measurable.of_eval
    intro b
    apply Measurable.of_eval
    intro j
    exact (measurable_pi_apply (coord b j)).comp clockScalar_measurable
  calc
    _ = ((Measure.infinitePi fun _ : Address => η.prod ξ).map
        (fun c b j => clockScalar c (coord b j))).map H := by
      rw [Measure.map_map (by fun_prop) hsrc]
      rfl
    _ = (Measure.infinitePi fun b : B => Measure.infinitePi fun j : BranchIndex =>
        (![η, ξ] : Fin 2 → Measure ℝ) (coord b j).2).map H := by rw [hblock]
    _ = Measure.infinitePi fun _ : B => ξ.prod
        (fieldLaw (sharedShiftLaw (Measure.dirac d) η ξ)) := by
      dsimp [H]
      rw [Measure.infinitePi_map_pi
        (μ := fun b : B => Measure.infinitePi fun j : BranchIndex =>
          (![η, ξ] : Fin 2 → Measure ℝ) (coord b j).2)
        (f := fun b (x : BranchIndex → ℝ) =>
          (x (Sum.inl ()), fun v =>
            (d, fun j => x (Sum.inr ⟨v, Sum.inl ()⟩) - x (Sum.inr ⟨v, Sum.inr j⟩))))
        (fun b => by fun_prop)]
      congr 1
      funext b
      have hb := oneBranchLaw d η ξ (root b)
      simpa [coord, H, Function.comp_def] using hb
    _ = _ := Measure.infinitePi_eq_pi
      (μ := fun _ : B => ξ.prod (fieldLaw (sharedShiftLaw (Measure.dirac d) η ξ)))

/-- Functions of disjoint sets of clock pairs have a product law. -/
private theorem map_pair_restrict {γ δ : Type*} [MeasurableSpace γ] [MeasurableSpace δ]
    (η ξ : Measure ℝ) [IsProbabilityMeasure η] [IsProbabilityMeasure ξ]
    (S T : Set Address) (hST : Disjoint S T)
    (F : (S → ℝ × ℝ) → γ) (G : (T → ℝ × ℝ) → δ)
    (hF : Measurable F) (hG : Measurable G) :
    (Measure.infinitePi fun _ : Address => η.prod ξ).map
        (fun c => (F (fun i : S => c i.1), G (fun i : T => c i.1))) =
      ((Measure.infinitePi fun _ : Address => η.prod ξ).map
        (fun c => F (fun i : S => c i.1))).prod
      ((Measure.infinitePi fun _ : Address => η.prod ξ).map
        (fun c => G (fun i : T => c i.1))) := by
  let P : Measure (Address → ℝ × ℝ) := Measure.infinitePi fun _ : Address => η.prod ξ
  have hi : iIndepFun (fun (u : Address) (c : Address → ℝ × ℝ) => c u) P :=
    iIndepFun_infinitePi (X := fun _ c => c) (fun _ => measurable_id)
  have hs := hi.indepFun_set S T hST (fun _ => measurable_pi_apply _)
  have hcomp := hs.comp hF hG
  exact hcomp.map_prod_eq_prod_map_map
    (hF.comp (Measurable.of_eval fun i : S => measurable_pi_apply i.1)).aemeasurable
    (hG.comp (Measurable.of_eval fun i : T => measurable_pi_apply i.1)).aemeasurable

/-- Independence is preserved by functions of disjoint clock supports. -/
private theorem map_pair_of_disjoint_support {γ δ : Type*} [MeasurableSpace γ]
    [MeasurableSpace δ] (η ξ : Measure ℝ) [IsProbabilityMeasure η]
    [IsProbabilityMeasure ξ] (S T : Set Address) (hST : Disjoint S T)
    (F : (Address → ℝ × ℝ) → γ) (G : (Address → ℝ × ℝ) → δ)
    (F' : (S → ℝ × ℝ) → γ) (G' : (T → ℝ × ℝ) → δ)
    (hF' : Measurable F') (hG' : Measurable G')
    (hF : ∀ c, F c = F' (fun i : S => c i.1))
    (hG : ∀ c, G c = G' (fun i : T => c i.1)) :
    (Measure.infinitePi fun _ : Address => η.prod ξ).map (fun c => (F c, G c)) =
      ((Measure.infinitePi fun _ : Address => η.prod ξ).map F).prod
        ((Measure.infinitePi fun _ : Address => η.prod ξ).map G) := by
  calc
    _ = (Measure.infinitePi fun _ : Address => η.prod ξ).map
        (fun c => (F' (fun i : S => c i.1), G' (fun i : T => c i.1))) := by
      apply Measure.map_congr
      filter_upwards [] with c
      rw [hF, hG]
    _ = _ := by
      rw [map_pair_restrict η ξ S T hST F' G' hF' hG']
      congr 1 <;> apply Measure.map_congr <;> filter_upwards [] with c
      · rw [hF]
      · rw [hG]

/-- The recovery and reproduction data extracted from the source clock field. -/
def boundaryData (d : ℕ) (A : Finset Address) (c : Address → ℝ × ℝ) :
    (↥(criticalDaryBoundary d A) → ℝ) ×
      (↥(criticalDaryBoundary d A) → ℝ × ReproductionField) :=
  (fun u => chaseEscapeBoundaryRecoveryTime u.1 (fun v => (c v).1),
   fun u => ((c u.1).2, fun v => reproduction d c (u.1 ++ v)))

/-- The underlying clock evaluations and their sums are measurable. -/
theorem measurable_boundaryData (d : ℕ) (A : Finset Address) :
    Measurable (boundaryData d A) := by
  fun_prop [boundaryData, chaseEscapeBoundaryRecoveryTime, reproduction]

/-- The boundary recovery vector has its joint ancestral law and is independent of the
infection clocks and the reproduction fields on the disjoint branches. -/
theorem map_boundaryData (d : ℕ) (A : Finset Address) (lam : ℝ) (hlam : 0 < lam)
    (hconn : ∀ u ∈ A, u.dropLast ∈ A) :
    letI : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
      isProbabilityMeasure_expMeasure zero_lt_one
    letI : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
    (chaseEscapeClockFieldLaw lam).map (boundaryData d A) =
      (subcriticalDaryRecoveryVectorLaw d A).prod
        (Measure.pi (fun _ : ↥(criticalDaryBoundary d A) =>
          (expMeasure lam).prod (fieldLaw
            (sharedShiftLaw (Measure.dirac d) (expMeasure 1) (expMeasure lam))))) := by
  classical
  let B := criticalDaryBoundary d A
  let S : Set Address := A
  let T : Set Address := {w | ∃ b : ↥B, ∃ v : Address, w = b.1 ++ v}
  let P : Measure (Address → ℝ × ℝ) :=
    Measure.infinitePi fun _ : Address => (expMeasure 1).prod (expMeasure lam)
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have hST : Disjoint S T := by
    apply Set.disjoint_left.2
    intro a ha
    rintro ⟨b, v, rfl⟩
    exact boundary_append_ne hconn ha b v rfl
  let F : (Address → ℝ × ℝ) → (↥B → ℝ) := fun c b =>
    chaseEscapeBoundaryRecoveryTime b.1 (fun u => (c u).1)
  let G : (Address → ℝ × ℝ) → (↥B → ℝ × ReproductionField) := fun c b =>
    ((c b.1).2, fun v => reproduction d c (b.1 ++ v))
  let F' : (S → ℝ × ℝ) → (↥B → ℝ) := fun r b =>
    ∑ k : Fin b.1.length, (r ⟨b.1.take k.val, boundary_take_mem hconn b k⟩).1
  let G' : (T → ℝ × ℝ) → (↥B → ℝ × ReproductionField) := fun r b =>
    ((r ⟨b.1, ⟨b, [], by simp⟩⟩).2, fun v => reproduction d
      (fun w => if h : b.1 ++ w ∈ T then r ⟨b.1 ++ w, h⟩ else (0, 0)) v)
  have hF'm : Measurable F' := by
    apply Measurable.of_eval
    intro b
    apply Finset.measurable_sum
    intro k _
    exact (measurable_pi_apply (⟨b.1.take k.val, boundary_take_mem hconn b k⟩ : S)).fst
  have hG'm : Measurable G' := by
    apply Measurable.of_eval
    intro b
    apply Measurable.prodMk ((measurable_pi_apply _).snd)
    apply Measurable.of_eval
    intro v
    fun_prop [reproduction]
  have hF : ∀ c, F c = F' (fun i : S => c i.1) := fun _ => rfl
  have hG : ∀ c, G c = G' (fun i : T => c i.1) := by
    intro c
    funext b
    apply Prod.ext
    · rfl
    · funext v
      have hmem0 : b.1 ++ v ∈ T := ⟨b, v, rfl⟩
      have hmem1 (j : ℕ) : b.1 ++ (v ++ [j + 1]) ∈ T := ⟨b, v ++ [j + 1], rfl⟩
      simp [G, G', reproduction, hmem0, hmem1, List.append_assoc]
  have hfirst : P.map (fun c u => (c u).1) = chaseEscapeRecoveryClockLaw := by
    dsimp [P, chaseEscapeRecoveryClockLaw]
    rw [Measure.infinitePi_map_pi]
    · congr 1
      funext u
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    · intro u
      exact measurable_fst
  have hrec : P.map F = subcriticalDaryRecoveryVectorLaw d A := by
    rw [subcriticalDaryRecoveryVectorLaw, ← hfirst, Measure.map_map]
    · rfl
    · fun_prop [chaseEscapeBoundaryRecoveryTime]
    · fun_prop
  have hbr : P.map G = Measure.pi (fun _ : ↥B => (expMeasure lam).prod
      (fieldLaw (sharedShiftLaw (Measure.dirac d) (expMeasure 1) (expMeasure lam)))) :=
    branchLaw d (fun b : ↥B => b.1) (boundary_append_inj hconn) _ _
  rw [chaseEscapeClockFieldLaw, dite_eq_left hlam]
  change P.map (fun c => (F c, G c)) = _
  rw [← hrec, ← hbr]
  exact map_pair_of_disjoint_support _ _ S T hST F G F' G' hF'm hG'm hF hG

end PredatorPreyTrees.Theorem5
