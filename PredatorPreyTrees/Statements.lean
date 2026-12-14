/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PredatorPreyTrees.Defs
public import PredatorPreyTrees.Proofs.Theorem1
public import PredatorPreyTrees.Proofs.Corollary2
public import PredatorPreyTrees.Proofs.Proposition3
public import PredatorPreyTrees.Proofs.Theorem4i
public import PredatorPreyTrees.Proofs.Theorem4ii
public import PredatorPreyTrees.Proofs.Theorem5i
public import PredatorPreyTrees.Proofs.Theorem5ii
public import PredatorPreyTrees.Proofs.Theorem9i
public import PredatorPreyTrees.Proofs.Theorem9ii
public import PredatorPreyTrees.Proofs.Proposition10i
public import PredatorPreyTrees.Proofs.Proposition10ii
public import PredatorPreyTrees.Proofs.Theorem6
public import PredatorPreyTrees.Proofs.Corollary7
public import PredatorPreyTrees.Proofs.Theorem8
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-!
# The results of *Predator-prey dynamics on infinite trees*

The numbered results of I. Kortchemski, *Predator-prey dynamics on infinite trees: a branching
random walk approach* (J. Theoret. Probab. 29, 2016), cited by their numbers.

Scope: Theorems 4 and 9 and Proposition 10 are stated for the infinite `d`-ary tree
(offspring distribution `ν = δ_d`, `d ≥ 2`). Theorem 9 is Theorem 1 of Aïdékon, Hu and Zindy,
stated here for the branching random walk of the paper only. Theorem 5 assumes `d ≥ 2`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal

namespace PredatorPreyTrees

open BGW.LocallyFinite BGW.BranchingRandomWalk

/-! ## The chase--escape process -/

/-- **Theorem 1** (coupling for the chase--escape process). On every tree `T`, the chase--escape
process `C(T, {∅}, 0)` of intensity `λ > 0` has the law of the process `X` built from the
branching random walks `R` and `I`. -/
theorem theorem_1 (T : Tree) (lam : ℝ) (hlam : 0 < lam) (μ : Measure ChaseEscapePath)
    (hμ : IsChaseEscapeLaw T lam {[]} μ) :
    μ = (clockLaw lam).map (couplingPath T 0) := by
  exact Theorem1.coupling_law T lam hlam μ hμ

/-- **Corollary 2.** Let `T` be a Galton--Watson tree with offspring distribution `ν`, run the
chase--escape process `C(T, {∅}, x)` (built as in Theorem 1, with the recovered vertex attached
at time `x`), and let `V` be the branching random walk with point process
`∑_{i ≤ U} δ_{E - Exp_i(λ)}` started from `x`. For every `n`, the number of infected vertices of
generation `n` has the law of the number `Z_n` of survivors of generation `n` of `V` killed at
`0`, and the total number of infected vertices has the law of the total number `Z` of
survivors. For `x = 0` the process built as in Theorem 1 is the chase--escape process by
Theorem 1. Theorem 1 is stated for `x = 0`; for `x > 0`, the process built as in Theorem 1 with
delay `x` (`couplingPath T x`) is taken here as the chase--escape process `C(T, {∅}, x)`. -/
theorem corollary_2 (ν : Measure ℕ) [IsProbabilityMeasure ν] (lam : ℝ) (hlam : 0 < lam)
    (x : ℝ) (hx : 0 ≤ x) :
    (∀ (n : ℕ) (s : Set ℕ∞),
      ((bienaymeLaw ν).prod (clockLaw lam))
          {p | generationInfectedCount (couplingPath p.1 x p.2) n ∈ s} =
        fieldLaw (chaseEscapeReproductionLaw ν lam) {ω | survivorCount x ω n ∈ s}) ∧
    ∀ s : Set ℕ∞,
      ((bienaymeLaw ν).prod (clockLaw lam)) {p | infectedCount (couplingPath p.1 x p.2) ∈ s} =
        fieldLaw (chaseEscapeReproductionLaw ν lam) {ω | killedProgeny x ω ∈ s} := by
  exact Corollary2.count_laws ν lam hlam x hx

/-- **Proposition 3** (Bordenave, Corollary 1.5 of his paper). Let `ν` have mean `d ∈ (1, ∞)` and `λ = λ_c`. For almost every
Galton--Watson tree `T` with offspring distribution `ν`, the chase--escape process
`C(T, {∅}, 0)` gets extinct almost surely. -/
theorem proposition_3 (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : 1 < (offspringMean ν).toReal) (hfin : offspringMean ν ≠ ⊤) :
    ∀ᵐ T ∂bienaymeLaw ν, ∀ μ : Measure ChaseEscapePath,
      IsChaseEscapeLaw T (criticalRate (offspringMean ν).toReal) {[]} μ →
        ∀ᵐ X ∂μ, GetsExtinct X := by
  exact Proposition3.of_corollary_2 ν hmean hfin
    (fun ν _ lam hlam x hx => corollary_2 ν lam hlam x hx)
    (fun T lam hlam μ hμ => theorem_1 T lam hlam μ hμ)

/-- **Theorem 4 (i)** (critical case; the special case `ν = δ_d` of the paper's Theorem 4). For `λ = λ_c`, the total number `Z`
of infected vertices of `C(T, {∅}, 0)` satisfies
`P(Z > n) ∼ (1 + √(d/(d-1))) / (n ln(n)²)`. -/
theorem theorem_4_i (d : ℕ) (hd : 2 ≤ d) (μ : Measure ChaseEscapePath)
    (hμ : IsChaseEscapeLaw (daryTree d) (criticalRate d) {[]} μ) :
    (fun n : ℕ => infectedTail μ n) ~[atTop]
      fun n : ℕ => (1 + Real.sqrt (d / (d - 1))) * (1 / (n * Real.log n ^ 2)) := by
  exact Theorem4.theorem_4_i_proof d hd μ hμ

/-- **Theorem 4 (ii)** (subcritical case; the special case `ν = δ_d` of the paper's Theorem 4). For `λ ∈ (0, λ_c)` there is a
constant `C₁ > 0` with `P(Z > n) ∼ C₁ n^{-(1 - λ + √Δ)² / (4(d-1)λ)}`. -/
theorem theorem_4_ii (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < criticalRate d) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ μ : Measure ChaseEscapePath,
      IsChaseEscapeLaw (daryTree d) lam {[]} μ →
        (fun n : ℕ => infectedTail μ n) ~[atTop]
          fun n : ℕ => C₁ * (n : ℝ) ^ (-subcriticalExponent d lam) := by
  exact Theorem4.theorem_4_ii_proof d hd lam hlam hsub

/-- **Theorem 5 (i)** (critical case). On the `d`-ary tree, `d ≥ 2`, let `A` be a finite
connected set of vertices containing the root (connected sets containing the root are those
closed under taking parents), and `Z_A` the total number of infected vertices of `C(T, A, 0)`.
For `λ = λ_c`,
`P(Z_A > n) ∼ (1 + √(d/(d-1))) · ∑_{u ∈ ∂A} |u| / (d (d - √(d(d-1)))^{|u|-1}) · 1/(n ln(n)²)`. -/
theorem theorem_5_i (d : ℕ) (hd : 2 ≤ d) (A : Finset Address) (hroot : [] ∈ A)
    (hpresent : ∀ u ∈ A, Present (daryTree d) u) (hconn : ∀ u ∈ A, u.dropLast ∈ A)
    (μ : Measure ChaseEscapePath) (hμ : IsChaseEscapeLaw (daryTree d) (criticalRate d) A μ) :
    (fun n : ℕ => infectedTail μ n) ~[atTop]
      fun n : ℕ => (1 + Real.sqrt (d / (d - 1))) *
        (∑ᶠ u ∈ outerBoundary (daryTree d) A,
          (u.length : ℝ) / (d * (d - Real.sqrt (d * (d - 1))) ^ (u.length - 1))) *
        (1 / (n * Real.log n ^ 2)) := by
  exact Theorem5.theorem_5_i_proof d hd A hroot hpresent hconn μ hμ

/-- **Theorem 5 (ii)** (subcritical case). In the setting of Theorem 5, for `λ ∈ (0, λ_c)`, with
`C₁` the constant of Theorem 4 (ii) and `ρ₋, ρ₊` defined in (2),
`P(Z_A > n) ∼ C₁ · λ/√Δ · ∑_{u ∈ ∂A} ((ρ₋ + λ)^{-|u|} - (ρ₊ + λ)^{-|u|}) · n^{-(1-λ+√Δ)²/(4(d-1)λ)}`.
The constant of Theorem 4 (ii) is the `C₁` for which its conclusion holds; it is unique, since a law
satisfying `IsChaseEscapeLaw` exists on every tree. -/
theorem theorem_5_ii (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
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
  exact Theorem5.theorem_5_ii_proof d hd lam hlam hsub C₁ hC₁ A hroot hpresent hconn μ hμ

/-! ## Killed branching random walks -/

/-- The branching random walk `V` of Corollary 2 on the `d`-ary tree (`ν = δ_d`): its point
process is `∑_{i ≤ d} δ_{E - Exp_i(λ)}`. -/
abbrev daryLaw (d : ℕ) (lam : ℝ) : Measure Reproduction :=
  chaseEscapeReproductionLaw (Measure.dirac d) lam

/-- **Theorem 9 (i)** (Aïdékon, Hu and Zindy, Theorem 1, for the walk of Corollary 2 on the
`d`-ary tree). For `λ = λ_c` the `ρ⋆`-tilted step law is a probability law, and for every
`x ≥ 0`, `P_x(Z > n) ∼ 1/(d-1) · R(x) e^{ρ⋆ x} (Q₀[e^{-ρ⋆ S_{τ₀⁻}}] - 1) / (n ln(n)²)`. -/
theorem theorem_9_i (d : ℕ) (hd : 2 ≤ d) :
    ∃ h : IsProbabilityMeasure (tiltedStep (daryLaw d (criticalRate d)) (rhoStar d)),
      ∀ x : ℝ, 0 ≤ x →
        (fun n : ℕ => killedTail (daryLaw d (criticalRate d)) x n) ~[atTop]
          fun n : ℕ => (1 / ((d : ℝ) - 1)) *
            @renewalFunction _ h x * Real.exp (rhoStar d * x) *
            (@undershootTransform _ h (rhoStar d) - 1) * (1 / (n * Real.log n ^ 2)) := by
  exact Theorem9.theorem_9_i_proof d hd

/-- **Theorem 9 (ii)** (Aïdékon, Hu and Zindy, Theorem 1, for the walk of Corollary 2 on the
`d`-ary tree). For `λ ∈ (0, λ_c)` the `ρ₊`-tilted step law is a probability law, and there is a
constant `C₁ > 0` such that for every `x ≥ 0`, `P_x(Z > n) ∼ C₁ R(x) e^{ρ₊ x} n^{-ρ₊/ρ₋}`. -/
theorem theorem_9_ii (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < criticalRate d) :
    ∃ h : IsProbabilityMeasure (tiltedStep (daryLaw d lam) (rhoPlus d lam)),
      ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ x : ℝ, 0 ≤ x →
        (fun n : ℕ => killedTail (daryLaw d lam) x n) ~[atTop]
          fun n : ℕ => C₁ * @renewalFunction _ h x * Real.exp (rhoPlus d lam * x) *
            (n : ℝ) ^ (-(rhoPlus d lam / rhoMinus d lam)) := by
  exact Theorem9.theorem_9_ii_proof d hd lam hlam hsub

/-- **Proposition 10 (i)** (on the `d`-ary tree). For `λ = λ_c` there is `C₂ > 0` such that
`P_x(Z > n) ≤ C₂ (x + 1) e^{ρ⋆ x} / (n ln(n)²)` for every `x ≥ 0` and `n ≥ 1` (written with the
denominator multiplied out: at `n = 1` the paper's denominator `n ln(n)²` vanishes, its bound
reads `+∞`, and the multiplied-out inequality holds trivially). -/
theorem proposition_10_i (d : ℕ) (hd : 2 ≤ d) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ x : ℝ, 0 ≤ x → ∀ n : ℕ, 1 ≤ n →
      killedTail (daryLaw d (criticalRate d)) x n * (n * Real.log n ^ 2) ≤
        C₂ * (x + 1) * Real.exp (rhoStar d * x) := by
  exact proposition_10_i_proof d hd

/-- **Proposition 10 (ii)** (on the `d`-ary tree). For `λ ∈ (0, λ_c)` there is `C₂ > 0` such
that `P_x(Z > n) ≤ C₂ e^{ρ₊ x} n^{-ρ₊/ρ₋}` for every `x ≥ 0` and `n ≥ 1`. -/
theorem proposition_10_ii (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < criticalRate d) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ x : ℝ, 0 ≤ x → ∀ n : ℕ, 1 ≤ n →
      killedTail (daryLaw d lam) x n ≤
        C₂ * Real.exp (rhoPlus d lam * x) * (n : ℝ) ^ (-(rhoPlus d lam / rhoMinus d lam)) := by
  exact proposition_10_ii_proof d hd lam hlam hsub

/-! ## The birth-and-assassination process -/

/-- **Theorem 6** (coupling for the birth-and-assassination process). For a timer law `κ`
concentrated on `(0, ∞)` and a birth rate `λ > 0`, the birth-and-assassination process and the
process `Y` built from the branching random walks `D` and `B` have the same law (on every
measurable set of paths). -/
theorem theorem_6 (κ : Measure ℝ) [IsProbabilityMeasure κ] (hκ : κ (Set.Iic 0) = 0)
    (lam : ℝ) (hlam : 0 < lam) (S : Set ChaseEscapePath) (hS : MeasurableSet S) :
    baFieldLaw κ lam (baPath ⁻¹' S) = baCouplingLaw κ lam (baCouplingPath ⁻¹' S) := by
  exact Theorem6.pathLaw κ hκ lam hlam S hS

/-- **Corollary 7.** Almost surely, the birth-and-assassination process becomes extinct if and
only if the branching random walk on `U` with point process
`δ_{K_∅ - Exp₁(λ)} + δ_{K_∅ - (Exp₁(λ) + Exp₂(λ))} + ⋯`, started from `0` and killed at `0`, has
finitely many individuals (that walk is read from the inputs of the process: the shift of the
children of `u` is its timer `K_u`, their displacements the arrival times of `P_u`). It is stated
as an almost-sure equivalence on the inputs `ω` of the process, which are the same for both
sides. -/
theorem corollary_7 (κ : Measure ℝ) [IsProbabilityMeasure κ] (hκ : κ (Set.Iic 0) = 0)
    (lam : ℝ) (hlam : 0 < lam) :
    ∀ᵐ ω ∂baFieldLaw κ lam, BAExtinct ω ↔ (baSurvivors ω).Finite := by
  exact Corollary7.ae_extinct_iff_finite κ hκ lam hlam

/-- **Theorem 8.** Assume that `φ(s) = E[e^{s K_∅}]` is finite on a neighbourhood of the origin
and that `min_{u > 0} λ u⁻¹ φ(u) = 1` (the minimum is attained, and `λ u⁻¹ φ(u) ≥ 1` wherever
`φ(u)` is finite). Then the birth-and-assassination process is stable: almost surely, at some
time no individual remains. -/
theorem theorem_8 (κ : Measure ℝ) [IsProbabilityMeasure κ] (hκ : κ (Set.Iic 0) = 0)
    (lam : ℝ) (hlam : 0 < lam)
    (hφ : ∃ ε > 0, ∀ s ∈ Set.Ioo (-ε) ε, Integrable (fun k => Real.exp (s * k)) κ)
    (hmin : ∃ u > 0, Integrable (fun k => Real.exp (u * k)) κ ∧ lam * mgf κ u / u = 1)
    (hge : ∀ u > 0, Integrable (fun k => Real.exp (u * k)) κ → 1 ≤ lam * mgf κ u / u) :
    ∀ᵐ ω ∂baFieldLaw κ lam, BAExtinct ω := by
  exact Theorem8.of_corollary_7 κ hκ lam hlam hφ hmin hge
    (fun κ _ hκ lam hlam => corollary_7 κ hκ lam hlam)

end PredatorPreyTrees
