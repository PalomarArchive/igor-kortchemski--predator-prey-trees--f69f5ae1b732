/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib

/-!
# Predator-prey dynamics on infinite trees: the main results

Lean 4 formalization of *Predator-prey dynamics on infinite trees: a branching random walk
approach* by Igor Kortchemski. This file states Theorem 1, Corollary 2, Proposition 3,
Theorem 4 (i) and (ii), Theorem 5 (i) and (ii), Theorem 6, Corollary 7, Theorem 8, Theorem 9 (i)
and (ii) and Proposition 10 (i) and (ii) with Mathlib imports only. Theorems 4 and 9 and
Proposition 10 are stated for the `d`-ary tree (`ν = δ_d`, `d ≥ 2`), where the paper's moment
assumptions hold trivially; the paper's Theorem 4 is for a general offspring law with mean `d`.
Theorem 5 is stated for `d ≥ 2` (its constants involve `d - 1` in denominators). This file
restates, under the names and with the bodies used in the full formalization (the modules
`PredatorPreyTrees` of the accompanying repository and the random-trees library `BGW`), every
definition these statements reach:

* locally finite plane trees (Ulam–Harris addresses, canonical offspring fields), the pruning of
  an offspring field and the Bienaymé–Galton–Watson law;
* branching random walks (reproduction fields, positions, the product law of a point process),
  the shared-shift point process, the tilted step law, the stopped renewal function and the
  undershoot of a real walk;
* the chase–escape process: vertex statuses, infection and recovery rates, the law of its
  finite-state chains on finite rooted subtrees, and the exponential clocks;
* the parameters `λ_c`, `Δ`, `ρ₋`, `ρ₊`, `ρ⋆`, the processes and walks of Theorems 1 and 6, the
  killed branching random walks of Corollaries 2 and 7, and the birth-and-assassination process.

Holes, supplied by the Solution. Each `sorry` below is one of two kinds:

* the fourteen statements (`-- statement`), proved with exactly the stated type;
* construction holes (`-- construction hole`): every theorem named `X._proof_N` (instance and
  well-definedness facts that Lean extracts from the elaborated definition `X`), the named
  lemmas `BGW.LocallyFinite.canonical_pruneRaw`, `PredatorPreyTrees.measurable_ceLastConfig` and
  `BGW.BranchingRandomWalk.ChaseEscapeStatus.enumList_nodup` used inside definitions, and the
  instances `PredatorPreyTrees.ceStepKernel_isMarkov` and
  `PredatorPreyTrees.instIsProbabilityMeasureReproductionChaseEscapeReproductionLaw` used by
  definitions and statements. They are not part of the claims.

There is one definition hole, whose value is not compared: `BGW.BranchingRandomWalk.position`
(in one file, its auxiliary matcher cannot be kept apart from those of `Present` and `pruneRaw`).
It is pinned down by the compared theorems `position_nil` and `position_cons`, its two defining
equations, which hold by `rfl` here and in the full formalization.

The local notations `realLit[…]` and `smulM[…]` and a few explicit `@`-terms spell instance
paths and auxiliary names of the full formalization; they change no value. The option
`bootstrap.genMatcherCode false`, set on `pruneRaw` only, keeps auxiliary matcher names aligned
with the full formalization; it changes no value either.
-/

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.auxLemma false
set_option warn.classDefReducibility false

noncomputable section

-- These spellings preserve the full formalization's instance paths, without changing the value.
macro "realLit[" k:num "," h:term "]" : term =>
  `(@OfNat.ofNat ℝ (nat_lit $k) (@instOfNatAtLeastTwo ℝ (nat_lit $k) Real.instNatCast $h))
macro "smulM[" h:term "]" : term =>
  `(@HSMul.hSMul ENNReal (MeasureTheory.Measure _) (MeasureTheory.Measure _)
    (@instHSMul ENNReal (MeasureTheory.Measure _) (@MeasureTheory.Measure.instSMul _ ENNReal _
      (@instSMulOfMul ENNReal (@Distrib.toMul ENNReal
        (@instDistribOfSemiring ENNReal (@CommSemiring.toSemiring ENNReal ENNReal.instCommSemiring))))
      $h)))

/-! ## Locally finite plane trees -/

namespace BGW.LocallyFinite

/-- A vertex address, with positive child indices and `[]` for the root. -/
abbrev Address := List ℕ
/-- A field assigning a finite offspring count to each address. -/
abbrev Offspring := Address → ℕ
/-- Invalid children have zero offspring; the condition propagates to descendants. -/
def Canonical (f : Offspring) : Prop :=
  ∀ (u : Address) (j : ℕ), ¬(1 ≤ j ∧ j ≤ f u) → f (u ++ [j]) = 0
/-- Canonical offspring fields describe possibly infinite, locally finite plane trees. -/
abbrev Tree := {f : Offspring // Canonical f}
/-- The number of children of the root. -/
def degree (T : Tree) : ℕ := T.val []
theorem child._proof_1 : ∀ (T : Tree) (j : ℕ) (u : Address) (k : ℕ),
    ¬(1 ≤ k ∧ k ≤ T.val (j :: u)) →
      T.val (@HAppend.hAppend Address (List ℕ) Address _ (j :: u) [k]) = 0 := by
  sorry -- construction hole
/-- The subtree rooted at child `j`. -/
def child (T : Tree) (j : ℕ) : Tree :=
  ⟨fun u => T.val (j :: u), child._proof_1 T j⟩
/-- `Present T u`: the address `u` (children numbered from `1`) is a vertex of `T`. -/
def Present (T : Tree) : Address → Prop
  | [] => True
  | j :: u => 1 ≤ j ∧ j ≤ degree T ∧ Present (child T j) u
-- In this single file, Lean would reuse `Present.match_1` for this pattern match; this option
-- creates `pruneRaw.match_1` as in the full formalization. Kernel terms are unaffected.
set_option bootstrap.genMatcherCode false in
/-- Keep the offspring count at an address only if every step of the address is a valid child
of the retained counts above it. -/
def pruneRaw (f : Offspring) : Address → ℕ
  | [] => f []
  | j :: u => if 1 ≤ j ∧ j ≤ f [] then pruneRaw (fun v => f (j :: v)) u else 0
theorem canonical_pruneRaw (f : Offspring) : Canonical (pruneRaw f) := by
  sorry -- construction hole
/-- The tree obtained from an offspring field by discarding the counts at absent addresses. -/
def prune (f : Offspring) : Tree := ⟨pruneRaw f, canonical_pruneRaw f⟩
open MeasureTheory
/-- Independent potential offspring counts, one for each address. -/
noncomputable def offspringFieldLaw (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    Measure Offspring :=
  Measure.infinitePi (fun _ : Address => μ)
/-- The Bienaymé–Galton–Watson law with offspring law `μ`. -/
noncomputable def bienaymeLaw (μ : Measure ℕ) [IsProbabilityMeasure μ] : Measure Tree :=
  (offspringFieldLaw μ).map prune
end BGW.LocallyFinite

section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal MeasureTheory

namespace BGW.LocallyFinite

/-- The mean offspring number of `μ`, in `[0, ∞]`. -/
noncomputable def offspringMean (μ : Measure ℕ) : ℝ≥0∞ :=
  ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ
end BGW.LocallyFinite
end

section
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace BGW.Probability.RealWalk

/-- The partial sum `ω 0 + ⋯ + ω (m-1)`. -/
def partialSum (ω : ℕ → ℝ) (m : ℕ) : ℝ := ∑ i ∈ Finset.range m, ω i
end BGW.Probability.RealWalk
end

/-! ## Branching random walks -/

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite
/-- A finite offspring count with potential real displacements; only coordinates below the
count are active. -/
abbrev Reproduction := ℕ × (ℕ → ℝ)
/-- An arbitrary reproduction datum at every potential address. -/
abbrev ReproductionField := Address → Reproduction
/-- Prune the offspring-count coordinates of a labelled field to a locally finite tree. -/
def tree (ω : ReproductionField) : Tree := prune (fun u => (ω u).1)
/-- The entire labelled field below child `j`. -/
def subfield (ω : ReproductionField) (j : ℕ) : ReproductionField := fun u => ω (j :: u)
/-- Positions along addresses, adding displacement `j - 1` when descending to child `j`.
A definition hole (its value is not compared): in one file its matcher cannot be kept apart from
those of `Present` and `pruneRaw`. It is pinned down by `position_nil` and `position_cons`. -/
def position (x : ℝ) (ω : ReproductionField) : Address → ℝ
  | [] => x
  | j :: u => position (x + (ω []).2 (j - 1)) (subfield ω j) u
/-- The position at the root is its initial value. -/
theorem position_nil (x : ℝ) (ω : ReproductionField) : position x ω [] = x := by
  rfl
/-- Descending to child `j` adds the displacement `j - 1` of the root. -/
theorem position_cons (x : ℝ) (ω : ReproductionField) (j : ℕ) (u : Address) :
    position x ω (j :: u) = position (x + (ω []).2 (j - 1)) (subfield ω j) u := by
  rfl
/-- The iid law of the full reproduction field. -/
def fieldLaw (L : Measure Reproduction) [IsProbabilityMeasure L] : Measure ReproductionField :=
  Measure.infinitePi (fun _ : Address => L)
/-- The one-generation displacement intensity. -/
def intensity (L : Measure Reproduction) [IsProbabilityMeasure L] : Measure ℝ :=
  Measure.sum fun i : ℕ => (L.restrict {r | i < r.1}).map (fun r => r.2 i)
/-- The law of `∑_{i ≤ U} δ_{E - ξ_i}` with `U ∼ μ`, `E ∼ η` and `ξ_i ∼ ξ` independent. -/
def sharedShiftLaw (μ : Measure ℕ) (η ξ : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η] [IsProbabilityMeasure ξ] :
    Measure Reproduction :=
  ((μ.prod η).prod (Measure.infinitePi fun _ : ℕ => ξ)).map
    (fun p => (p.1.1, fun i => p.1.2 - p.2 i))
end BGW.BranchingRandomWalk
end

section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite
/-- The exponential moment of the one-generation intensity, in `[0, ∞]`. -/
noncomputable def exponentialIntensity (L : Measure Reproduction) [IsProbabilityMeasure L]
    (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (Real.exp (t * y)) ∂intensity L
end BGW.BranchingRandomWalk
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite
/-- The one-generation displacement intensity weighted by `exp (t * y)`. -/
def weightedIntensity (L : Measure Reproduction) [IsProbabilityMeasure L]
    (t : ℝ) : Measure ℝ :=
  (intensity L).withDensity (fun y => ENNReal.ofReal (Real.exp (t * y)))
theorem tiltedStepLaw._proof_1 :
    @IsScalarTower ENNReal ENNReal ENNReal
      (@Algebra.toSMul ENNReal ENNReal ENNReal.instCommSemiring
        (@CommSemiring.toSemiring ENNReal ENNReal.instCommSemiring)
        (@Algebra.id ENNReal ENNReal.instCommSemiring))
      (@instSMulOfMul ENNReal (@Distrib.toMul ENNReal
        (@instDistribOfSemiring ENNReal (@CommSemiring.toSemiring ENNReal ENNReal.instCommSemiring))))
      (@Algebra.toSMul ENNReal ENNReal ENNReal.instCommSemiring
        (@CommSemiring.toSemiring ENNReal ENNReal.instCommSemiring)
        (@Algebra.id ENNReal ENNReal.instCommSemiring)) := by
  sorry -- construction hole
/-- The normalized exponentially tilted displacement law. -/
def tiltedStepLaw (L : Measure Reproduction) [IsProbabilityMeasure L]
    (t : ℝ) : Measure ℝ :=
  smulM[tiltedStepLaw._proof_1] (exponentialIntensity L t)⁻¹ (weightedIntensity L t)
/-- The real walk started at `x` with increments `ξ`. -/
def walkPositions (x : ℝ) (ξ : ℕ → ℝ) (n : ℕ) : ℝ :=
  x + BGW.Probability.RealWalk.partialSum ξ n
/-- The first weak return to the nonnegative half-line at a positive time, with `⊤` if there is
no such return. -/
def firstNonnegative (S : ℕ → ℝ) : ℕ∞ :=
  MeasureTheory.hittingAfter (fun n (_ : Unit) => S n) (Set.Ici 0) 1 ()
/-- The first strict-negative entrance, including time zero, with `⊤` if there is none. -/
def firstNegative (S : ℕ → ℝ) : ℕ∞ :=
  MeasureTheory.hittingAfter (fun n (_ : Unit) => S n) (Set.Iio 0) 0 ()
/-- The stopped renewal function `Q₀[∑_{j < τ*} 1{S_j ≥ -x}]` of the walk with step law `ν`. -/
def stoppedRenewal (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ ξ, ∑' j : ℕ,
    if (j : ℕ∞) < firstNonnegative (walkPositions 0 ξ) then
      Set.indicator (Set.Ici (-x)) (fun _ => (1 : ℝ≥0∞)) (walkPositions 0 ξ j)
    else 0
    ∂Measure.infinitePi (fun _ : ℕ => ν)
/-- The undershoot `-S_τ > 0` at the first strictly negative position `τ`, with value zero if
there is none. -/
noncomputable def firstNegativeUndershoot (S : ℕ → ℝ) : ℝ :=
  if firstNegative S = ⊤ then 0 else -S (firstNegative S).toNat
end BGW.BranchingRandomWalk
end

/-! ## The chase–escape process -/

section
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite
set_option backward.isDefEq.respectTransparency false in
/-- The three states of a vertex in the chase–escape process. -/
inductive ChaseEscapeStatus where
  | S | I | R
  deriving DecidableEq
-- The `Fintype` instance that `deriving Fintype` generates, written out so that its two proofs
-- are construction holes (the derived proofs use module-private auxiliary lemmas).
/-- The list of the three statuses. -/
abbrev ChaseEscapeStatus.enumList : List ChaseEscapeStatus := [.S, .I, .R]
theorem ChaseEscapeStatus.enumList_nodup : ChaseEscapeStatus.enumList.Nodup := by
  sorry -- construction hole
theorem instFintypeChaseEscapeStatus._proof_1 :
    ∀ x : ChaseEscapeStatus, x ∈ (⟨↑ChaseEscapeStatus.enumList, ChaseEscapeStatus.enumList_nodup⟩ :
      Finset ChaseEscapeStatus) := by
  sorry -- construction hole
/-- The statuses form a finite type. -/
instance instFintypeChaseEscapeStatus : Fintype ChaseEscapeStatus :=
  ⟨⟨↑ChaseEscapeStatus.enumList, ChaseEscapeStatus.enumList_nodup⟩,
    instFintypeChaseEscapeStatus._proof_1⟩
/-- The discrete measurable space on vertex statuses. -/
instance chaseEscapeStatusMeasurableSpace : MeasurableSpace ChaseEscapeStatus := ⊤
/-- A configuration assigns a status to every potential address. -/
abbrev ChaseEscapeConfig := Address → ChaseEscapeStatus
/-- A product-measurable chase–escape path, indexed by nonnegative real time. -/
abbrev ChaseEscapePath := ℝ≥0 → ChaseEscapeConfig
/-- A configuration on a finite ancestor-closed subtree. -/
abbrev ChaseEscapeFiniteConfig (U : Finset Address) := ↥U → ChaseEscapeStatus
/-- A path on a finite ancestor-closed subtree. -/
abbrev ChaseEscapeFinitePath (U : Finset Address) := ℝ≥0 → ChaseEscapeFiniteConfig U
/-- The number of infected children and the possible infected parent of `u`. -/
def chaseEscapeInfectedNeighbours (T : Tree) (c : ChaseEscapeConfig) (u : Address) : ℕ :=
  (∑ j ∈ Finset.Icc 1 (T.val u), if c (u ++ [j]) = .I then 1 else 0) +
    if u ≠ [] ∧ c u.dropLast = .I then 1 else 0
/-- The number of recovered children, parent, and external recovered parent of the root. -/
def chaseEscapeRecoveredNeighbours (T : Tree) (c : ChaseEscapeConfig) (u : Address) : ℕ :=
  (∑ j ∈ Finset.Icc 1 (T.val u), if c (u ++ [j]) = .R then 1 else 0) +
    (if u ≠ [] ∧ c u.dropLast = .R then 1 else 0) + if u = [] then 1 else 0
/-- A susceptible present vertex is infected at rate `λ` times its infected neighbours. -/
def chaseEscapeInfectionRate (T : Tree) (lam : ℝ) (c : ChaseEscapeConfig) (u : Address) : ℝ :=
  if 0 < lam ∧ Present T u ∧ c u = .S then lam * chaseEscapeInfectedNeighbours T c u else 0
/-- An infected vertex recovers at the number of its recovered neighbours, including the external
recovered parent of the root. -/
def chaseEscapeRecoveryRate (T : Tree) (c : ChaseEscapeConfig) (u : Address) : ℝ :=
  if Present T u ∧ c u = .I then chaseEscapeRecoveredNeighbours T c u else 0
/-- Initially `A` is infected and every other present vertex is susceptible. -/
def chaseEscapeInitialConfig (T : Tree) (A : Finset Address) : ChaseEscapeConfig :=
  fun u => if Present T u then if u ∈ A then .I else .S else .S
/-- A finite ancestor-closed subtree containing the root. -/
def IsChaseEscapeSubtree (T : Tree) (U : Finset Address) : Prop :=
  [] ∈ U ∧ (∀ u ∈ U, Present T u) ∧ ∀ u ∈ U, u.dropLast ∈ U
/-- Restrict a full configuration to a finite subtree. -/
def chaseEscapeRestrictConfig (U : Finset Address) (c : ChaseEscapeConfig) :
    ChaseEscapeFiniteConfig U := fun u => c u.1
/-- Restrict a full product path to a finite subtree. -/
def chaseEscapeRestrictPath (U : Finset Address) (X : ChaseEscapePath) :
    ChaseEscapeFinitePath U := fun t => chaseEscapeRestrictConfig U (X t)
/-- A potential transition changes the status at one vertex of `U`. -/
abbrev ChaseEscapeTransition (U : Finset Address) := Σ _u : ↥U, ChaseEscapeStatus
/-- Apply a one-vertex transition to a finite configuration. -/
def chaseEscapeApplyTransition {U : Finset Address} (c : ChaseEscapeFiniteConfig U)
    (q : ChaseEscapeTransition U) : ChaseEscapeFiniteConfig U :=
  Function.update c q.1 q.2
theorem chaseEscapeClockFieldLaw._proof_1 :
    IsProbabilityMeasure (expMeasure (1 : ℝ)) := by
  sorry -- construction hole
/-- Independent unit recovery and rate-`λ` infection clocks at every potential address (the zero
measure for `λ ≤ 0`). -/
def chaseEscapeClockFieldLaw (lam : ℝ) : Measure (Address → ℝ × ℝ) :=
  if h : 0 < lam then
    let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := chaseEscapeClockFieldLaw._proof_1
    let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure h
    Measure.infinitePi fun _ : Address => (expMeasure 1).prod (expMeasure lam)
  else 0
end BGW.BranchingRandomWalk
end
/-! ## Definitions of the paper -/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace PredatorPreyTrees

open BGW.LocallyFinite BGW.BranchingRandomWalk

/-! ### The law of the chase–escape process -/

/-- Extend a configuration on a finite subtree `U` by susceptible vertices outside `U`. -/
def ceExtendConfig (U : Finset Address) (c : ChaseEscapeFiniteConfig U) : ChaseEscapeConfig :=
  fun u => if h : u ∈ U then c ⟨u, h⟩ else .S

/-- The rate of a one-vertex transition of a configuration on `U`: `S → I` at the infection rate,
`I → R` at the recovery rate, every other transition at rate `0`. -/
def ceTransitionRate (T : Tree) (lam : ℝ) (U : Finset Address)
    (c : ChaseEscapeFiniteConfig U) (q : ChaseEscapeTransition U) : ℝ :=
  if q.2 = .I then chaseEscapeInfectionRate T lam (ceExtendConfig U c) q.1
  else if q.2 = .R then chaseEscapeRecoveryRate T (ceExtendConfig U c) q.1
  else 0

/-- The total outgoing rate of a configuration on `U`. -/
def ceTotalRate (T : Tree) (lam : ℝ) (U : Finset Address) (c : ChaseEscapeFiniteConfig U) : ℝ :=
  ∑ q : ChaseEscapeTransition U, ceTransitionRate T lam U c q

theorem ceTransitionMeasure._proof_1 :
    @IsScalarTower ENNReal ENNReal ENNReal
      (@Algebra.toSMul ENNReal ENNReal ENNReal.instCommSemiring
        (@CommSemiring.toSemiring ENNReal ENNReal.instCommSemiring)
        (@Algebra.id ENNReal ENNReal.instCommSemiring))
      (@instSMulOfMul ENNReal (@Distrib.toMul ENNReal
        (@instDistribOfSemiring ENNReal (@CommSemiring.toSemiring ENNReal ENNReal.instCommSemiring))))
      (@Algebra.toSMul ENNReal ENNReal ENNReal.instCommSemiring
        (@CommSemiring.toSemiring ENNReal ENNReal.instCommSemiring)
        (@Algebra.id ENNReal ENNReal.instCommSemiring)) := by
  sorry -- construction hole

/-- The unnormalized jump measure: each transition weighted by its rate. -/
def ceTransitionMeasure (T : Tree) (lam : ℝ) (U : Finset Address)
    (c : ChaseEscapeFiniteConfig U) : Measure (ChaseEscapeFiniteConfig U) :=
  ∑ q : ChaseEscapeTransition U, smulM[ceTransitionMeasure._proof_1] (ENNReal.ofReal
    (ceTransitionRate T lam U c q)) (Measure.dirac (chaseEscapeApplyTransition c q))

/-- The law of the holding time and next configuration from `c`: an exponential holding time of
the total rate, independent of a jump chosen with probability proportional to its rate; the
configuration is absorbing (holding time `0`, same configuration) when the total rate is `0`. -/
def ceExitMeasure (T : Tree) (lam : ℝ) (U : Finset Address)
    (c : ChaseEscapeFiniteConfig U) : Measure (ℝ × ChaseEscapeFiniteConfig U) :=
  if ceTotalRate T lam U c = 0 then Measure.dirac (0, c)
  else (expMeasure (ceTotalRate T lam U c)).prod
    (smulM[ceTransitionMeasure._proof_1] (ENNReal.ofReal (ceTotalRate T lam U c))⁻¹
      (ceTransitionMeasure T lam U c))

theorem ceExitKernel._proof_1 : ∀ (U : Finset Address), Countable (↥U → ChaseEscapeStatus) := by
  sorry -- construction hole

theorem ceExitKernel._proof_2 :
    ∀ (U : Finset Address), MeasurableSingletonClass (↥U → ChaseEscapeStatus) := by
  sorry -- construction hole

/-- The holding-time and jump kernel of the finite-state chain. -/
def ceExitKernel (T : Tree) (lam : ℝ) (U : Finset Address) :
    Kernel (ChaseEscapeFiniteConfig U) (ℝ × ChaseEscapeFiniteConfig U) :=
  @Kernel.ofFunOfCountable _ _ _ _ (ceExitKernel._proof_1 U) (ceExitKernel._proof_2 U)
    (ceExitMeasure T lam U)

/-- The last configuration of a trajectory up to step `n` depends measurably on it. -/
theorem measurable_ceLastConfig (U : Finset Address) (n : ℕ) :
    Measurable (fun h : Π _i : Finset.Iic n, ℝ × ChaseEscapeFiniteConfig U =>
      (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2) := by
  sorry -- construction hole

theorem ceStepKernel._proof_1 : ∀ (n : ℕ), n ∈ Finset.Iic n := by
  sorry -- construction hole

/-- The step kernel of the chain: the exit kernel applied to the current configuration. -/
def ceStepKernel (T : Tree) (lam : ℝ) (U : Finset Address) (n : ℕ) :
    Kernel (Π _i : Finset.Iic n, ℝ × ChaseEscapeFiniteConfig U)
      (ℝ × ChaseEscapeFiniteConfig U) :=
  (ceExitKernel T lam U).comap (fun h => (h ⟨n, ceStepKernel._proof_1 n⟩).2)
    (measurable_ceLastConfig U n)

/-- The step kernel is a Markov kernel. -/
instance ceStepKernel_isMarkov (T : Tree) (lam : ℝ) (U : Finset Address) (n : ℕ) :
    IsMarkovKernel (ceStepKernel T lam U n) := by
  sorry -- construction hole

/-- The law of the sequence of (holding time, configuration) pairs of the chain on `U`, started
from the initial configuration (`A` infected, the rest of `U` susceptible). -/
def ceRateClockLaw (T : Tree) (lam : ℝ) (A U : Finset Address) :
    Measure (ℕ → ℝ × ChaseEscapeFiniteConfig U) :=
  Kernel.trajMeasure
    (Measure.dirac (0, chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A)))
    (ceStepKernel T lam U)

/-- The time of the `n`-th jump: the sum of the first `n` holding times. -/
def ceJumpTime {U : Finset Address} (z : ℕ → ℝ × ChaseEscapeFiniteConfig U) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, (z (k + 1)).1

open scoped Classical in
/-- The piecewise-constant path of a sequence of (holding time, configuration) pairs: at time `t`,
the configuration after the last jump before `t`; if there is none, the configuration after
`2|U|` steps (each vertex changes state at most twice). -/
def ceJumpPath {U : Finset Address} (z : ℕ → ℝ × ChaseEscapeFiniteConfig U) :
    ChaseEscapeFinitePath U :=
  fun t => if h : ∃ n : ℕ, (t : ℝ) < ceJumpTime z (n + 1) then
      (z (Nat.find h)).2
    else (z (2 * U.card)).2

/-- The law of the chase–escape chain on the finite rooted subtree `U`. -/
def ceFiniteRateLaw (T : Tree) (lam : ℝ) (A U : Finset Address) :
    Measure (ChaseEscapeFinitePath U) :=
  (ceRateClockLaw T lam A U).map ceJumpPath

theorem IsChaseEscapeLaw._proof_1 : OuterMeasureClass (Measure ChaseEscapePath) ChaseEscapePath := by
  sorry -- construction hole

/-- `μ` is the law of the chase–escape process on `T` with infection intensity `λ`, started with
`A` infected, every other vertex susceptible, and a recovered vertex attached to the root: a
probability measure on paths whose restriction to every finite rooted subtree `U` is the law of the
chain on `U`, and under which `X t u = S` almost surely for each fixed time `t` and each vertex `u`
outside `T`. This last condition is coordinatewise: it does not make almost every path
susceptible outside `T` at all times at once. That pathwise property belongs to the standard
realization: for `A = {∅}` and `λ > 0`, Theorem 1 identifies every such `μ` with the law of
`couplingPath T 0 c` under `c ∼ clockLaw λ`, and for every `c` that path is susceptible outside
`T` at every time. -/
def IsChaseEscapeLaw (T : Tree) (lam : ℝ) (A : Finset Address) (μ : Measure ChaseEscapePath) :
    Prop :=
  IsProbabilityMeasure μ ∧
    (∀ U, IsChaseEscapeSubtree T U →
      μ.map (chaseEscapeRestrictPath U) = ceFiniteRateLaw T lam A U) ∧
    ∀ (t : ℝ≥0) (u : Address), ¬ Present T u →
      Filter.Eventually (fun X : ChaseEscapePath => X t u = ChaseEscapeStatus.S)
        (@MeasureTheory.ae ChaseEscapePath (Measure ChaseEscapePath) _ IsChaseEscapeLaw._proof_1 μ)

/-! ### Parameters -/

theorem criticalRate._proof_1 : Nat.AtLeastTwo (1 + 1) := by
  sorry -- construction hole

/-- The critical infection intensity `λ_c = 2d - 1 - 2√(d(d-1))` for mean offspring number `d`. -/
def criticalRate (d : ℝ) : ℝ :=
  realLit[2, criticalRate._proof_1] * d - 1 -
    realLit[2, criticalRate._proof_1] * Real.sqrt (d * (d - 1))

/-- The discriminant `Δ = λ² - 2λ(2d - 1) + 1`. -/
def discriminant (d lam : ℝ) : ℝ :=
  lam ^ 2 - realLit[2, criticalRate._proof_1] * lam * (realLit[2, criticalRate._proof_1] * d - 1) + 1

/-- `ρ₋ = (1 - λ - √Δ) / 2`, equation (2) of the paper. -/
def rhoMinus (d lam : ℝ) : ℝ :=
  (1 - lam - Real.sqrt (discriminant d lam)) / realLit[2, criticalRate._proof_1]

/-- `ρ₊ = (1 - λ + √Δ) / 2`, equation (2) of the paper. -/
def rhoPlus (d lam : ℝ) : ℝ :=
  (1 - lam + Real.sqrt (discriminant d lam)) / realLit[2, criticalRate._proof_1]

/-- `ρ⋆ = (1 - λ_c) / 2`, the critical exponent `ρ⋆` of the paper at `λ = λ_c`. -/
def rhoStar (d : ℝ) : ℝ := (1 - criticalRate d) / realLit[2, criticalRate._proof_1]

theorem subcriticalExponent._proof_1 : Nat.AtLeastTwo (3 + 1) := by
  sorry -- construction hole

/-- The subcritical tail exponent `(1 - λ + √Δ)² / (4(d - 1)λ)` of Theorems 4 and 5. -/
def subcriticalExponent (d lam : ℝ) : ℝ :=
  (1 - lam + Real.sqrt (discriminant d lam)) ^ 2 /
    (realLit[4, subcriticalExponent._proof_1] * (d - 1) * lam)

/-! ### Trees -/

/-- The infinite `d`-ary tree: every vertex has exactly `d` children. -/
def daryTree (d : ℕ) : Tree := prune (fun _ => d)

/-- The vertices of `T` outside `A` at graph distance one from `A` (the set `∂A` of the paper).
Two vertices are adjacent when one is the parent of the other. -/
def outerBoundary (T : Tree) (A : Finset Address) : Set Address :=
  {u | Present T u ∧ u ∉ A ∧
    ∃ v ∈ A, (u ≠ [] ∧ u.dropLast = v) ∨ (v ≠ [] ∧ v.dropLast = u)}

/-! ### The chase–escape process -/

/-- Independent clocks at every vertex: `(c u).1 ∼ Exp(1)` (recovery) and `(c u).2 ∼ Exp(λ)`
(infection), all independent. -/
def clockLaw (lam : ℝ) : Measure (Address → ℝ × ℝ) := chaseEscapeClockFieldLaw lam

/-- The branching random walk `R` of Theorem 1, with displacements `Exp(1)`, started at `x` plus
an independent `Exp(1)`: `R(u) = x + ∑_{v ∈ ⟦∅, u⟧} (c v).1`. The delay `x` is the time at which
the recovered vertex is attached to the root (Corollary 2); Theorem 1 has `x = 0`. -/
def recoveryWalk (x : ℝ) (c : Address → ℝ × ℝ) (u : Address) : ℝ :=
  x + ∑ k ∈ Finset.range (u.length + 1), (c (u.take k)).1

/-- The branching random walk `I` of Theorem 1, with displacements `Exp(λ)`, started at `0`:
`I(u) = ∑_{v ∈ ⟧∅, u⟧} (c v).2`. -/
def infectionWalk (c : Address → ℝ × ℝ) (u : Address) : ℝ :=
  ∑ k ∈ Finset.range u.length, (c (u.take (k + 1))).2

/-- `W(u) = R(parent of u) - I(u)`, with `R(parent of ∅) = 0`. -/
def gapWalk (x : ℝ) (c : Address → ℝ × ℝ) (u : Address) : ℝ :=
  (if u = [] then 0 else recoveryWalk x c u.dropLast) - infectionWalk c u

/-- `W(v) ≥ 0` for every `v ∈ ⟦∅, u⟧`. -/
def GapNonneg (x : ℝ) (c : Address → ℝ × ℝ) (u : Address) : Prop :=
  ∀ k ∈ Finset.range (u.length + 1), 0 ≤ gapWalk x c (u.take k)

open scoped Classical in
/-- The process `X_t(u)` of Theorem 1 on the tree `T` (with delay `x`): `I` if `I(u) ≤ t < R(u)`
and `W ≥ 0` on `⟦∅, u⟧`, `R` if `R(u) ≤ t` and `W ≥ 0` on `⟦∅, u⟧`, `S` otherwise (in particular
at every vertex not in `T`). -/
def couplingPath (T : Tree) (x : ℝ) (c : Address → ℝ × ℝ) : ChaseEscapePath :=
  fun t u =>
    if Present T u ∧ GapNonneg x c u then
      if recoveryWalk x c u ≤ t then .R
      else if infectionWalk c u ≤ t then .I else .S
    else .S

/-- The vertices that have been infected along a path: those infected or recovered at some
integer time. Sampling at countably many times makes the count measurable. Its reading as the set
of vertices ever infected, at any real time, belongs to the standard realization: in
`couplingPath T x c` the status of each vertex is `S`, then `I`, then `R` as time grows (a phase
may be empty), never going back, so a vertex infected or recovered at some real time is so at
every later integer time. For `A = {∅}` and `λ > 0`, Theorem 1 then gives the count, under every
law satisfying `IsChaseEscapeLaw`, the law of the number of vertices infected or recovered at
some real time in `couplingPath T 0 c` under `c ∼ clockLaw λ`. -/
def everInfected (X : ChaseEscapePath) : Set Address :=
  {u | ∃ n : ℕ, X n u = .I ∨ X n u = .R}

/-- The total number of vertices that have been infected (possibly infinite). -/
def infectedCount (X : ChaseEscapePath) : ℕ∞ := (everInfected X).encard

/-- The number of vertices of generation `n` that have been infected. -/
def generationInfectedCount (X : ChaseEscapePath) (n : ℕ) : ℕ∞ :=
  {u ∈ everInfected X | u.length = n}.encard

/-- The process gets extinct: at some time no vertex is infected. -/
def GetsExtinct (X : ChaseEscapePath) : Prop :=
  ∃ t : ℝ≥0, ∀ u : Address, X t u ≠ .I

/-- `P(Z > n)` for the total number `Z` of infected vertices under the path law `μ`. -/
def infectedTail (μ : Measure ChaseEscapePath) (n : ℕ) : ℝ :=
  (μ {X | (n : ℕ∞) < infectedCount X}).toReal

/-! ### Branching random walks killed at the origin -/

/-- The individuals of the branching random walk from `x` whose displacement stayed nonnegative
along their ancestral line, `{u ∈ T ; V(v) ≥ 0 for every v ∈ ⟦∅, u⟧}`. -/
def survivors (x : ℝ) (ω : ReproductionField) : Set Address :=
  {u | Present (tree ω) u ∧ ∀ k ∈ Finset.range (u.length + 1), 0 ≤ position x ω (u.take k)}

/-- `Z_n`: the number of survivors of generation `n`. -/
def survivorCount (x : ℝ) (ω : ReproductionField) (n : ℕ) : ℕ∞ :=
  {u ∈ survivors x ω | u.length = n}.encard

/-- `Z`: the total number of survivors, the total progeny of the killed branching random walk. -/
def killedProgeny (x : ℝ) (ω : ReproductionField) : ℕ∞ := (survivors x ω).encard

theorem chaseEscapeReproductionLaw._proof_1 : IsProbabilityMeasure (expMeasure (1 : ℝ)) := by
  sorry -- construction hole

/-- The point-process law `∑_{i ≤ U} δ_{E - Exp_i(λ)}` of Corollary 2, with `U ∼ ν`, `E ∼ Exp(1)`
and `Exp_i(λ)` independent. Only `λ > 0` is meaningful; for `λ ≤ 0` the value is an arbitrary
probability law (the Dirac mass at the empty litter), so that the definition needs no proof. -/
def chaseEscapeReproductionLaw (ν : Measure ℕ) [IsProbabilityMeasure ν] (lam : ℝ) :
    Measure Reproduction :=
  if hlam : 0 < lam then
    letI : IsProbabilityMeasure (expMeasure (1 : ℝ)) := chaseEscapeReproductionLaw._proof_1
    letI : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
    sharedShiftLaw ν (expMeasure 1) (expMeasure lam)
  else Measure.dirac (0, fun _ => 0)

/-- The law of Corollary 2 is a probability measure. -/
instance instIsProbabilityMeasureReproductionChaseEscapeReproductionLaw (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (lam : ℝ) :
    IsProbabilityMeasure (chaseEscapeReproductionLaw ν lam) := by
  sorry -- construction hole

/-- `P_x(Z > n)` for the killed branching random walk of point process `L` started from `x`. -/
def killedTail (L : Measure Reproduction) [IsProbabilityMeasure L] (x : ℝ) (n : ℕ) : ℝ :=
  (fieldLaw L {ω | (n : ℕ∞) < killedProgeny x ω}).toReal

/-- The step law of the random walk `(S_n)` under `Q` of Section 2.2: for `f ≥ 0`,
`Q[f(S₁ - S₀)] = E₀[∑_{|u|=1} f(V(u)) e^{ρ V(u)}]` (normalized by its total mass, which is one
at the exponents used by the paper). -/
def tiltedStep (L : Measure Reproduction) [IsProbabilityMeasure L] (ρ : ℝ) : Measure ℝ :=
  tiltedStepLaw L ρ

/-- The renewal function `R(x) = Q₀[∑_{j=0}^{τ* - 1} 1{S_j ≥ -x}]`, `τ* = inf{j ≥ 1 ; S_j ≥ 0}`,
of the walk with step law `ξ`. -/
def renewalFunction (ξ : Measure ℝ) [IsProbabilityMeasure ξ] (x : ℝ) : ℝ :=
  (stoppedRenewal ξ x).toReal

/-- `Q₀[e^{-ρ S_{τ₀⁻}}]`, `τ₀⁻ = inf{k ≥ 0 ; S_k < 0}`, for the walk with step law `ξ` started at
`0`. -/
def undershootTransform (ξ : Measure ℝ) [IsProbabilityMeasure ξ] (ρ : ℝ) : ℝ :=
  ∫ s, Real.exp (ρ * firstNegativeUndershoot (walkPositions 0 s))
    ∂Measure.infinitePi (fun _ : ℕ => ξ)

/-! ### The birth-and-assassination process -/

/-- The randomness of the birth-and-assassination process at a label `u`: the timer `K_u` and the
inter-arrival times of the Poisson process `P_u` (its `k`-th arrival is at
`∑_{i < k+1} (ω u).2 i`). -/
abbrev BAField := Address → ℝ × (ℕ → ℝ)

/-- The law of the inputs: `K_u ∼ κ` and i.i.d. `Exp(λ)` inter-arrival times (so that each `P_u`
is a Poisson process of rate `λ`), independent over `u`. -/
def baFieldLaw (κ : Measure ℝ) (lam : ℝ) : Measure BAField :=
  Measure.infinitePi fun _ : Address =>
    κ.prod (Measure.infinitePi fun _ : ℕ => expMeasure lam)

/-- A label of `U = ⋃ₙ ℕⁿ`: a finite sequence of positive integers. -/
def IsLabel (u : Address) : Prop := ∀ j ∈ u, 1 ≤ j

/-- The `k`-th arrival time (`k ≥ 1`) of the Poisson process `P_u`. -/
def arrivalTime (ω : BAField) (u : Address) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, (ω u).2 i

/-- The time at which the label `u` would enter the system: `0` for `∅`, and for `u = v k` the
`k`-th arrival time of `P_v` after the birth of `v`. -/
def birthTime (ω : BAField) (u : Address) : ℝ :=
  ∑ i ∈ Finset.range u.length, arrivalTime ω (u.take i) (u.getD i 0)

/-- The time at which `u` is removed: `T_∅ = K_∅` and `T_{vk} = T_v + K_{vk}`. -/
def removalTime (ω : BAField) (u : Address) : ℝ :=
  ∑ k ∈ Finset.range (u.length + 1), (ω (u.take k)).1

/-- The label `u` enters the system: every strict ancestor `v` of `u` produced its child on the
path to `u` before being removed (`v` produces offspring until time `T_v`). -/
def IsBorn (ω : BAField) (u : Address) : Prop :=
  IsLabel u ∧ ∀ k ∈ Finset.range u.length, birthTime ω (u.take (k + 1)) ≤ removalTime ω (u.take k)

open scoped Classical in
/-- The birth-and-assassination process as a path in `{S, I, R}^U`: `S` before birth, `I` (alive)
from its birth to its removal, `R` (removed) afterwards. -/
def baPath (ω : BAField) : ChaseEscapePath :=
  fun t u =>
    if IsBorn ω u then
      if removalTime ω u ≤ t then .R
      else if birthTime ω u ≤ t then .I else .S
    else .S

/-- The process is extinct: at some time no individual is alive. -/
def BAExtinct (ω : BAField) : Prop :=
  ∃ t : ℝ≥0, ∀ u : Address, baPath ω t u ≠ .I

/-- The inputs of Theorem 6: a starting point `D₀ ∼ K_∅`, and at each label `u` a displacement
`K_u` of `D` and the inter-arrival times of the displacements of `B`. -/
abbrev BACouplingField := ℝ × (Address → ℝ × (ℕ → ℝ))

/-- The law of the inputs of Theorem 6: all independent, `D₀, K_u ∼ κ`, inter-arrivals
`Exp(λ)`. -/
def baCouplingLaw (κ : Measure ℝ) (lam : ℝ) : Measure BACouplingField :=
  κ.prod (baFieldLaw κ lam)

/-- `D(u) = D₀ + ∑_{v ∈ ⟧∅, u⟧} K_v`, the branching random walk with displacements `K` started at
`D₀`. -/
def walkD (ω : BACouplingField) (u : Address) : ℝ :=
  ω.1 + ∑ k ∈ Finset.range u.length, (ω.2 (u.take (k + 1))).1

/-- `B`, the branching random walk on `U` started at `0` whose `k`-th child is displaced by
`Exp₁(λ) + ⋯ + Exp_k(λ)`. -/
def walkB (ω : BACouplingField) (u : Address) : ℝ :=
  ∑ i ∈ Finset.range u.length,
    ∑ j ∈ Finset.range (u.getD i 0), (ω.2 (u.take i)).2 j

/-- `V'(u) = D(parent of u) - B(u)`, with `D(parent of ∅) = 0`. -/
def walkV' (ω : BACouplingField) (u : Address) : ℝ :=
  (if u = [] then 0 else walkD ω u.dropLast) - walkB ω u

open scoped Classical in
/-- The process `Y_t(u)` of Theorem 6. -/
def baCouplingPath (ω : BACouplingField) : ChaseEscapePath :=
  fun t u =>
    if IsLabel u ∧ ∀ k ∈ Finset.range (u.length + 1), 0 ≤ walkV' ω (u.take k) then
      if walkD ω u ≤ t then .R
      else if walkB ω u ≤ t then .I else .S
    else .S

/-- The branching random walk on `U` with point process
`δ_{K - Exp₁(λ)} + δ_{K - (Exp₁(λ) + Exp₂(λ))} + ⋯`, started at `0`, read from a field of inputs:
the children of `v` share the shift `K_v = (ω v).1` and the `k`-th child is displaced by
`K_v - ((ω v).2 0 + ⋯ + (ω v).2 (k - 1))`. -/
def baWalk (ω : BAField) (u : Address) : ℝ :=
  ∑ i ∈ Finset.range u.length,
    ((ω (u.take i)).1 - ∑ j ∈ Finset.range (u.getD i 0), (ω (u.take i)).2 j)

/-- The individuals of that walk killed at `0`: labels whose ancestral displacements stayed
nonnegative. -/
def baSurvivors (ω : BAField) : Set Address :=
  {u | IsLabel u ∧ ∀ k ∈ Finset.range (u.length + 1), 0 ≤ baWalk ω (u.take k)}

/-- `φ(s) = E[e^{s K}]` for `K ∼ κ` (as a Bochner integral; the statements also require
integrability). -/
def mgf (κ : Measure ℝ) (s : ℝ) : ℝ := ∫ k, Real.exp (s * k) ∂κ

end PredatorPreyTrees

/-! ## The results -/

open Asymptotics

namespace PredatorPreyTrees

open BGW.LocallyFinite BGW.BranchingRandomWalk

/-! ### The chase–escape process -/

/-- **Theorem 1** (coupling for the chase–escape process). On every tree `T`, the chase–escape
process `C(T, {∅}, 0)` of intensity `λ > 0` has the law of the process `X` built from the
branching random walks `R` and `I`. -/
theorem theorem_1 (T : Tree) (lam : ℝ) (hlam : 0 < lam) (μ : Measure ChaseEscapePath)
    (hμ : IsChaseEscapeLaw T lam {[]} μ) :
    μ = (clockLaw lam).map (couplingPath T 0) := by
  sorry -- statement

/-- **Corollary 2.** Let `T` be a Galton–Watson tree with offspring distribution `ν`, run the
chase–escape process `C(T, {∅}, x)` (built as in Theorem 1, with the recovered vertex attached
at time `x`), and let `V` be the branching random walk with point process
`∑_{i ≤ U} δ_{E - Exp_i(λ)}` started from `x`. For every `n`, the number of infected vertices of
generation `n` has the law of the number `Z_n` of survivors of generation `n` of `V` killed at
`0`, and the total number of infected vertices has the law of the total number `Z` of
survivors. For `x = 0` the process built as in Theorem 1 is the chase–escape process by
Theorem 1. Theorem 1 is stated for `x = 0`; for `x > 0`, the process built as in Theorem 1 with
delay `x` (`couplingPath T x`) is taken here as the chase–escape process `C(T, {∅}, x)`. -/
theorem corollary_2 (ν : Measure ℕ) [IsProbabilityMeasure ν] (lam : ℝ) (hlam : 0 < lam)
    (x : ℝ) (hx : 0 ≤ x) :
    (∀ (n : ℕ) (s : Set ℕ∞),
      ((bienaymeLaw ν).prod (clockLaw lam))
          {p | generationInfectedCount (couplingPath p.1 x p.2) n ∈ s} =
        fieldLaw (chaseEscapeReproductionLaw ν lam) {ω | survivorCount x ω n ∈ s}) ∧
    ∀ s : Set ℕ∞,
      ((bienaymeLaw ν).prod (clockLaw lam)) {p | infectedCount (couplingPath p.1 x p.2) ∈ s} =
        fieldLaw (chaseEscapeReproductionLaw ν lam) {ω | killedProgeny x ω ∈ s} := by
  sorry -- statement

/-- **Proposition 3** (Bordenave, Corollary 1.5 of his paper). Let `ν` have mean `d ∈ (1, ∞)` and `λ = λ_c`. For almost every
Galton–Watson tree `T` with offspring distribution `ν`, the chase–escape process
`C(T, {∅}, 0)` gets extinct almost surely. -/
theorem proposition_3 (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : 1 < (offspringMean ν).toReal) (hfin : offspringMean ν ≠ ⊤) :
    ∀ᵐ T ∂bienaymeLaw ν, ∀ μ : Measure ChaseEscapePath,
      IsChaseEscapeLaw T (criticalRate (offspringMean ν).toReal) {[]} μ →
        ∀ᵐ X ∂μ, GetsExtinct X := by
  sorry -- statement

/-- **Theorem 4 (i)** (critical case; the special case `ν = δ_d` of the paper's Theorem 4). For `λ = λ_c`, the total number `Z`
of infected vertices of `C(T, {∅}, 0)` satisfies
`P(Z > n) ∼ (1 + √(d/(d-1))) / (n ln(n)²)`. -/
theorem theorem_4_i (d : ℕ) (hd : 2 ≤ d) (μ : Measure ChaseEscapePath)
    (hμ : IsChaseEscapeLaw (daryTree d) (criticalRate d) {[]} μ) :
    (fun n : ℕ => infectedTail μ n) ~[atTop]
      fun n : ℕ => (1 + Real.sqrt (d / (d - 1))) * (1 / (n * Real.log n ^ 2)) := by
  sorry -- statement

/-- **Theorem 4 (ii)** (subcritical case; the special case `ν = δ_d` of the paper's Theorem 4). For `λ ∈ (0, λ_c)` there is a
constant `C₁ > 0` with `P(Z > n) ∼ C₁ n^{-(1 - λ + √Δ)² / (4(d-1)λ)}`. -/
theorem theorem_4_ii (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < criticalRate d) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ μ : Measure ChaseEscapePath,
      IsChaseEscapeLaw (daryTree d) lam {[]} μ →
        (fun n : ℕ => infectedTail μ n) ~[atTop]
          fun n : ℕ => C₁ * (n : ℝ) ^ (-subcriticalExponent d lam) := by
  sorry -- statement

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
  sorry -- statement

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
  sorry -- statement

/-! ### Killed branching random walks -/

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
  sorry -- statement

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
  sorry -- statement

/-- **Proposition 10 (i)** (on the `d`-ary tree). For `λ = λ_c` there is `C₂ > 0` such that
`P_x(Z > n) ≤ C₂ (x + 1) e^{ρ⋆ x} / (n ln(n)²)` for every `x ≥ 0` and `n ≥ 1` (written with the
denominator multiplied out: at `n = 1` the paper's denominator `n ln(n)²` vanishes, its bound
reads `+∞`, and the multiplied-out inequality holds trivially). -/
theorem proposition_10_i (d : ℕ) (hd : 2 ≤ d) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ x : ℝ, 0 ≤ x → ∀ n : ℕ, 1 ≤ n →
      killedTail (daryLaw d (criticalRate d)) x n * (n * Real.log n ^ 2) ≤
        C₂ * (x + 1) * Real.exp (rhoStar d * x) := by
  sorry -- statement

/-- **Proposition 10 (ii)** (on the `d`-ary tree). For `λ ∈ (0, λ_c)` there is `C₂ > 0` such
that `P_x(Z > n) ≤ C₂ e^{ρ₊ x} n^{-ρ₊/ρ₋}` for every `x ≥ 0` and `n ≥ 1`. -/
theorem proposition_10_ii (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < criticalRate d) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ x : ℝ, 0 ≤ x → ∀ n : ℕ, 1 ≤ n →
      killedTail (daryLaw d lam) x n ≤
        C₂ * Real.exp (rhoPlus d lam * x) * (n : ℝ) ^ (-(rhoPlus d lam / rhoMinus d lam)) := by
  sorry -- statement

/-! ### The birth-and-assassination process -/

/-- **Theorem 6** (coupling for the birth-and-assassination process). For a timer law `κ`
concentrated on `(0, ∞)` and a birth rate `λ > 0`, the birth-and-assassination process and the
process `Y` built from the branching random walks `D` and `B` have the same law (on every
measurable set of paths). -/
theorem theorem_6 (κ : Measure ℝ) [IsProbabilityMeasure κ] (hκ : κ (Set.Iic 0) = 0)
    (lam : ℝ) (hlam : 0 < lam) (S : Set ChaseEscapePath) (hS : MeasurableSet S) :
    baFieldLaw κ lam (baPath ⁻¹' S) = baCouplingLaw κ lam (baCouplingPath ⁻¹' S) := by
  sorry -- statement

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
  sorry -- statement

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
  sorry -- statement

end PredatorPreyTrees
