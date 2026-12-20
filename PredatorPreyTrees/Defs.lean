/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.ChaseEscapeCTMC
public import BGW.BranchingRandomWalk.KilledRenewal
public import BGW.BranchingRandomWalk.CriticalUndershoot
public import BGW.LocallyFinite.Law
public import BGW.LocallyFinite.SurvivalBridges
public import Mathlib.Probability.Distributions.Exponential

/-!
# Definitions for *Predator-prey dynamics on infinite trees*

The objects used by the statements of I. Kortchemski, *Predator-prey dynamics on infinite trees:
a branching random walk approach* (J. Theoret. Probab. 29, 2016).

Trees, vertices, the chase--escape process and branching random walks come from the library
`random-trees-lean`:

* a vertex is an `Address` (a list of positive integers, `[]` being the root `∅`), and a
  locally finite plane tree is a `Tree`, with `Present T u` for `u ∈ T`;
* `IsChaseEscapeLaw T λ A μ` (defined below) says that `μ` is the law of the chase--escape process
  `C(T, A, 0)` of infection intensity `λ`: infected vertices infect susceptible neighbours at rate
  `λ`, recovered vertices make infected neighbours recover at rate `1`, initially `A` is infected,
  every other vertex susceptible, and a recovered vertex is attached to the root;
* a branching random walk is a `ReproductionField` (a litter size and displacements at every
  vertex) under the product law `fieldLaw L` of a point-process law `L`; `sharedShiftLaw ν η ξ`
  is the law of `∑_{i ≤ U} δ_{E - ξ_i}` with `U ∼ ν`, `E ∼ η` and `ξ_i ∼ ξ` independent.

The paper's Theorem 1 and Theorem 6 express both processes through branching random walks; the
corresponding paths are defined here.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace PredatorPreyTrees

open BGW.LocallyFinite BGW.BranchingRandomWalk

/-! ## The chase--escape process

The law of the chase--escape process is specified by its finite-state Markov chains on finite
rooted subtrees. The definitions below repeat, word for word and under public names, those of
`random-trees-lean` (`BGW.BranchingRandomWalk.ChaseEscapeRateLaw` and the module-private
definitions it rests on), so that the statements can be restated with Mathlib imports only;
`isChaseEscapeLaw_iff` in `PredatorPreyTrees.RateLaw` proves the two predicates equivalent. -/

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

/-- The unnormalized jump measure: each transition weighted by its rate. -/
def ceTransitionMeasure (T : Tree) (lam : ℝ) (U : Finset Address)
    (c : ChaseEscapeFiniteConfig U) : Measure (ChaseEscapeFiniteConfig U) :=
  ∑ q : ChaseEscapeTransition U, ENNReal.ofReal
    (ceTransitionRate T lam U c q) • Measure.dirac (chaseEscapeApplyTransition c q)

/-- The law of the holding time and next configuration from `c`: an exponential holding time of
the total rate, independent of a jump chosen with probability proportional to its rate; the
configuration is absorbing (holding time `0`, same configuration) when the total rate is `0`. -/
def ceExitMeasure (T : Tree) (lam : ℝ) (U : Finset Address)
    (c : ChaseEscapeFiniteConfig U) : Measure (ℝ × ChaseEscapeFiniteConfig U) :=
  if ceTotalRate T lam U c = 0 then Measure.dirac (0, c)
  else (expMeasure (ceTotalRate T lam U c)).prod
    ((ENNReal.ofReal (ceTotalRate T lam U c))⁻¹ • ceTransitionMeasure T lam U c)

/-- The holding-time and jump kernel of the finite-state chain. -/
def ceExitKernel (T : Tree) (lam : ℝ) (U : Finset Address) :
    Kernel (ChaseEscapeFiniteConfig U) (ℝ × ChaseEscapeFiniteConfig U) :=
  Kernel.ofFunOfCountable (ceExitMeasure T lam U)

theorem ceTransitionRate_nonneg (T : Tree) (lam : ℝ) (U : Finset Address)
    (c : ChaseEscapeFiniteConfig U) (q : ChaseEscapeTransition U) :
    0 ≤ ceTransitionRate T lam U c q := by
  unfold ceTransitionRate
  split_ifs
  · unfold chaseEscapeInfectionRate
    split_ifs with h
    · exact mul_nonneg h.1.le (Nat.cast_nonneg _)
    · exact le_rfl
  · unfold chaseEscapeRecoveryRate
    split_ifs <;> positivity
  · exact le_rfl

theorem ceTotalRate_nonneg (T : Tree) (lam : ℝ) (U : Finset Address)
    (c : ChaseEscapeFiniteConfig U) : 0 ≤ ceTotalRate T lam U c :=
  Finset.sum_nonneg fun q _ => ceTransitionRate_nonneg T lam U c q

theorem ceTransitionMeasure_univ (T : Tree) (lam : ℝ) (U : Finset Address)
    (c : ChaseEscapeFiniteConfig U) :
    ceTransitionMeasure T lam U c Set.univ = ENNReal.ofReal (ceTotalRate T lam U c) := by
  unfold ceTotalRate
  rw [ENNReal.ofReal_sum_of_nonneg fun q _ => ceTransitionRate_nonneg T lam U c q]
  simp [ceTransitionMeasure]

/-- The exit kernel is a Markov kernel. -/
instance ceExitKernel_isMarkov (T : Tree) (lam : ℝ) (U : Finset Address) :
    IsMarkovKernel (ceExitKernel T lam U) := by
  constructor
  intro c
  change IsProbabilityMeasure (ceExitMeasure T lam U c)
  have hnonneg := ceTotalRate_nonneg T lam U c
  have hmass := ceTransitionMeasure_univ T lam U c
  by_cases h : ceTotalRate T lam U c = 0
  · rw [ceExitMeasure, ite_eq_left h]
    infer_instance
  · have hpos : 0 < ceTotalRate T lam U c := lt_of_le_of_ne hnonneg (Ne.symm h)
    let _ : IsProbabilityMeasure (expMeasure (ceTotalRate T lam U c)) :=
      isProbabilityMeasure_expMeasure hpos
    constructor
    simp [ceExitMeasure, h, Measure.prod_apply, hmass,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top]

/-- The last configuration of a trajectory up to step `n` depends measurably on it. -/
theorem measurable_ceLastConfig (U : Finset Address) (n : ℕ) :
    Measurable (fun h : Π _i : Finset.Iic n, ℝ × ChaseEscapeFiniteConfig U =>
      (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2) := by
  fun_prop

/-- The step kernel of the chain: the exit kernel applied to the current configuration. -/
def ceStepKernel (T : Tree) (lam : ℝ) (U : Finset Address) (n : ℕ) :
    Kernel (Π _i : Finset.Iic n, ℝ × ChaseEscapeFiniteConfig U)
      (ℝ × ChaseEscapeFiniteConfig U) :=
  (ceExitKernel T lam U).comap (fun h => (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2)
    (measurable_ceLastConfig U n)

/-- The step kernel is a Markov kernel. -/
instance ceStepKernel_isMarkov (T : Tree) (lam : ℝ) (U : Finset Address) (n : ℕ) :
    IsMarkovKernel (ceStepKernel T lam U n) := by
  unfold ceStepKernel
  infer_instance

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

/-- The law of the chase--escape chain on the finite rooted subtree `U`. -/
def ceFiniteRateLaw (T : Tree) (lam : ℝ) (A U : Finset Address) :
    Measure (ChaseEscapeFinitePath U) :=
  (ceRateClockLaw T lam A U).map ceJumpPath

/-- `μ` is the law of the chase--escape process on `T` with infection intensity `λ`, started with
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
      ∀ᵐ X ∂μ, X t u = ChaseEscapeStatus.S

/-! ## Parameters -/

/-- The critical infection intensity `λ_c = 2d - 1 - 2√(d(d-1))` for mean offspring number `d`. -/
def criticalRate (d : ℝ) : ℝ := 2 * d - 1 - 2 * Real.sqrt (d * (d - 1))

/-- The discriminant `Δ = λ² - 2λ(2d - 1) + 1`. -/
def discriminant (d lam : ℝ) : ℝ := lam ^ 2 - 2 * lam * (2 * d - 1) + 1

/-- `ρ₋ = (1 - λ - √Δ) / 2`, equation (2) of the paper. -/
def rhoMinus (d lam : ℝ) : ℝ := (1 - lam - Real.sqrt (discriminant d lam)) / 2

/-- `ρ₊ = (1 - λ + √Δ) / 2`, equation (2) of the paper. -/
def rhoPlus (d lam : ℝ) : ℝ := (1 - lam + Real.sqrt (discriminant d lam)) / 2

/-- `ρ⋆ = (1 - λ_c) / 2`, the critical exponent `ρ⋆` of the paper at `λ = λ_c`. -/
def rhoStar (d : ℝ) : ℝ := (1 - criticalRate d) / 2

/-- The subcritical tail exponent `(1 - λ + √Δ)² / (4(d - 1)λ)` of Theorems 4 and 5. -/
def subcriticalExponent (d lam : ℝ) : ℝ :=
  (1 - lam + Real.sqrt (discriminant d lam)) ^ 2 / (4 * (d - 1) * lam)

/-! ## Trees -/

/-- The infinite `d`-ary tree: every vertex has exactly `d` children. -/
def daryTree (d : ℕ) : Tree := prune (fun _ => d)

/-- The vertices of `T` outside `A` at graph distance one from `A` (the set `∂A` of the paper).
Two vertices are adjacent when one is the parent of the other. -/
def outerBoundary (T : Tree) (A : Finset Address) : Set Address :=
  {u | Present T u ∧ u ∉ A ∧
    ∃ v ∈ A, (u ≠ [] ∧ u.dropLast = v) ∨ (v ≠ [] ∧ v.dropLast = u)}

/-! ## The chase--escape process -/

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

/-! ## Branching random walks killed at the origin -/

/-- The individuals of the branching random walk from `x` whose displacement stayed nonnegative
along their ancestral line, `{u ∈ T ; V(v) ≥ 0 for every v ∈ ⟦∅, u⟧}`. -/
def survivors (x : ℝ) (ω : ReproductionField) : Set Address :=
  {u | Present (tree ω) u ∧ ∀ k ∈ Finset.range (u.length + 1), 0 ≤ position x ω (u.take k)}

/-- `Z_n`: the number of survivors of generation `n`. -/
def survivorCount (x : ℝ) (ω : ReproductionField) (n : ℕ) : ℕ∞ :=
  {u ∈ survivors x ω | u.length = n}.encard

/-- `Z`: the total number of survivors, the total progeny of the killed branching random walk. -/
def killedProgeny (x : ℝ) (ω : ReproductionField) : ℕ∞ := (survivors x ω).encard

/-- The point-process law `∑_{i ≤ U} δ_{E - Exp_i(λ)}` of Corollary 2, with `U ∼ ν`, `E ∼ Exp(1)`
and `Exp_i(λ)` independent. Only `λ > 0` is meaningful; for `λ ≤ 0` the value is an arbitrary
probability law (the Dirac mass at the empty litter), so that the definition needs no proof. -/
def chaseEscapeReproductionLaw (ν : Measure ℕ) [IsProbabilityMeasure ν] (lam : ℝ) :
    Measure Reproduction :=
  if hlam : 0 < lam then
    letI : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
    letI : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
    sharedShiftLaw ν (expMeasure 1) (expMeasure lam)
  else Measure.dirac (0, fun _ => 0)

instance (ν : Measure ℕ) [IsProbabilityMeasure ν] (lam : ℝ) :
    IsProbabilityMeasure (chaseEscapeReproductionLaw ν lam) := by
  unfold chaseEscapeReproductionLaw
  split_ifs with hlam
  · let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
    let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
    infer_instance
  · infer_instance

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

/-! ## The birth-and-assassination process -/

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

/-! ### The coupling of Theorem 6 -/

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

/-! ### The killed branching random walk of Corollary 7 -/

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
