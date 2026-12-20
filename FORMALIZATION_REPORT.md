# Formalization report

## Purpose and scope

This report records how far the Lean formalization covers the numbered results of the paper, and
where the formal statements or arguments differ from the written ones in substance. It is written
for a reader who wants to know what is proved, in what form, and how strongly that is checked. It
does not log every Lean edit.

- **Paper and version:** Igor Kortchemski, *Predator-prey dynamics on infinite trees: a branching
  random walk approach*, arXiv:1312.4933v2. Statements were checked against the TeX source of that
  version. Page numbers below are those of arXiv v2.
- **Publication status:** published, J. Theoret. Probab. 29 (2016), 1027–1046, DOI
  [10.1007/s10959-015-0603-2](https://doi.org/10.1007/s10959-015-0603-2). The journal version uses
  the same numbering of results as arXiv v2.
- **Declared formalization scope:** the author's decision. Every numbered result of the paper is in
  scope: Theorems 1, 4, 5, 6, 8 and 9, Corollaries 2 and 7, Proposition 3 and Proposition 10, which
  makes 14 Lean statements (Theorems 4, 5 and 9 and Proposition 10 have two parts, (i) and (ii)).
  Theorem 9 is Theorem 1 of Aïdékon, Hu and Zindy, which the paper cites; it is stated only for the
  paper's branching random walk. Theorem 1, Corollary 2, Proposition 3, Theorem 5 (with
  $d\ge2$), Theorem 6, Corollary 7 and Theorem 8 are in the paper's generality. Theorems 4 and 9 and
  Proposition 10 are stated for the $d$-ary tree ($\nu=\delta_d$, $d\ge2$) only. Out of scope: the
  conjecture of Section 2.4 and the remarks.
- **Lean repository:** `igor-kortchemski/predator-prey-trees` on GitHub, public since December
  2026, namespace and module `PredatorPreyTrees`. The checks below were run in December 2026 on
  commit `7ef8547`; later commits change only documentation and metadata.
- **Lean/Mathlib versions:** Lean `v4.35.0`; Mathlib `v4.35.0`
  (`56a005855ea17e0b0958f73ec801ae140b0a1679`); random-trees-lean `v1.0.1`
  (`3fe0ebb65a83f140bcdc288df6a00d659476cba3`), imported as the Lake package `bgw` with root
  namespace `BGW`.

**Outcome.** All 14 statements are proved in Lean. No `sorry` and no custom axiom is used, and the
axioms are the standard `propext`, `Classical.choice` and `Quot.sound`. Some statements differ from
the written ones in a way that matters: Theorem 5 requires $d\ge2$, Corollary 2 for $x>0$ rests on
a convention, and Theorems 4, 5, 9 and Proposition 10 are for the $d$-ary tree only; see
"Substantive differences". Theorem 8 is stated with the paper's hypotheses; its proof uses only
part of them (D9), and the stronger statement this gives is neither a declaration nor compared.
The statements were approved by the author before the proofs were written.

## Result correspondence

Every row has **Coverage: Complete** within the declared scope. The **Form** column reads as
follows:

- **Exact:** same content, up to the representation choices listed in "Definitions and modelling
  choices".
- **Restricted:** the paper's generality is cut down by the declared scope (the $d$-ary tree, or
  the paper's branching random walk).
- **Convention:** a point the paper leaves implicit is given an explicit reading.

All declarations are in the namespace `PredatorPreyTrees` and in
`PredatorPreyTrees/Statements.lean`; each proof lives in `PredatorPreyTrees/Proofs/`. Library names
are abbreviated with `BRW` for `BGW.BranchingRandomWalk`.

| # | Paper result | Location (arXiv v2) | Lean declaration | Form | Proof correspondence | Note |
| --- | --- | --- | --- | --- | --- | --- |
| 1 | Theorem 1 | p. 3 | [`theorem_1`](PredatorPreyTrees/Statements.lean#L52) | Exact | Library: `BRW.chaseEscapeCTMC_eq_clockCoupling` (with `chaseEscapeClockPathLaw_rateLaw`, `chaseEscapeRateLaw_unique`); `Proofs/Theorem1.lean` matches `couplingPath` with the library's clock path | Equality of laws on the whole path space, for every law satisfying `IsChaseEscapeLaw` |
| 2 | Corollary 2 | p. 4 | [`corollary_2`](PredatorPreyTrees/Statements.lean#L66) | Convention | Proved here (`Proofs/Corollary2.lean`) from the library's `prune`, `bienaymeLaw`, `fieldLaw` and `sharedShiftLaw` | For $x>0$ the delayed process is `couplingPath T x` (D1) |
| 3 | Proposition 3 | p. 5 | [`proposition_3`](PredatorPreyTrees/Statements.lean#L80) | Exact | Proved here (`Proofs/Proposition3.lean`, `CriticalKilled*.lean`) from Corollary 2, Theorem 1 and the library's critical tilted walk | Different route (D4); `hfin` is redundant (D5) |
| 4 | Theorem 4 (i) | p. 5 | [`theorem_4_i`](PredatorPreyTrees/Statements.lean#L92) | Restricted | Reduction to the library's Aïdékon–Hu–Zindy asymptotics at $x=0$ (`Proofs/Theorem4i.lean`) | $\nu=\delta_d$ (D2) |
| 5 | Theorem 4 (ii) | p. 5 | [`theorem_4_ii`](PredatorPreyTrees/Statements.lean#L100) | Restricted | Same, with the library's subcritical root constant (`Proofs/Theorem4ii.lean`) | $\nu=\delta_d$; $C_1$ chosen before the path law (D2) |
| 6 | Theorem 5 (i) | p. 6 | [`theorem_5_i`](PredatorPreyTrees/Statements.lean#L113) | Restricted | Library finite-set tail theorems, linked to the process here (`Proofs/Theorem5*.lean`) | $d\ge2$ (D3) |
| 7 | Theorem 5 (ii) | p. 6 | [`theorem_5_ii`](PredatorPreyTrees/Statements.lean#L128) | Restricted | Library `tendsto_subcriticalDaryConnectedFiniteSetTail`, existence and uniqueness of the rate law; $C_1$ identified by uniqueness of limits | $d\ge2$; shared $C_1$ as a hypothesis (D3, D6) |
| 8 | Theorem 6 | p. 7 | [`theorem_6`](PredatorPreyTrees/Statements.lean#L199) | Exact | Proved here (`Proofs/Theorem6.lean`); not in the library | `hκ` unused (D7) |
| 9 | Corollary 7 | p. 7 | [`corollary_7`](PredatorPreyTrees/Statements.lean#L211) | Exact | Proved here (`Proofs/Corollary7.lean`), including non-explosion of the birth process | Almost-sure equivalence on the inputs (D8); `hκ` unused (D7) |
| 10 | Theorem 8 | p. 8 | [`theorem_8`](PredatorPreyTrees/Statements.lean#L220) | Exact | Proved here from Corollary 7 and a first-moment bound (`Proofs/Theorem8.lean`) | Different route (D9); the declaration keeps the paper's `hφ` and `hge`, which the proof does not use (D7) |
| 11 | Theorem 9 (i) | p. 10 | [`theorem_9_i`](PredatorPreyTrees/Statements.lean#L153) | Restricted | Library `BRW.ahzCriticalDaryFixedStartTail`; constants matched here (`Proofs/Theorem9i.lean`) | Cited result, paper's walk only (D10) |
| 12 | Theorem 9 (ii) | p. 10 | [`theorem_9_ii`](PredatorPreyTrees/Statements.lean#L165) | Restricted | Library `BRW.ahzSubcriticalFixedStartTail` and `subcriticalRootConstant` (`Proofs/Theorem9ii.lean`) | Cited result, paper's walk only (D10) |
| 13 | Proposition 10 (i) | p. 11 | [`proposition_10_i`](PredatorPreyTrees/Statements.lean#L178) | Restricted | Library `critical_dary_progeny_tail_le` (`Proofs/Proposition10i.lean`) | Denominator multiplied out (D11) |
| 14 | Proposition 10 (ii) | p. 11 | [`proposition_10_ii`](PredatorPreyTrees/Statements.lean#L186) | Restricted | Library `subcritical_dary_progeny_tail_le` (`Proofs/Proposition10ii.lean`) | — |

The Comparator check (below) covers all 14 statements.

### What comes from random-trees-lean and what was proved here

random-trees-lean `v1.0.1` contains, in its own encoding and in `BGW/BranchingRandomWalk`, the
chase–escape process as a continuous-time Markov chain on finite subtrees with its existence and
uniqueness, the coupling of Theorem 1, the Aïdékon–Hu–Zindy asymptotics and progeny estimates for
killed branching random walks on the $d$-ary tree, and the finite-set tail theorems. This
repository adds the following:

- **Paper-facing definitions and statements** (`Defs.lean`, `Statements.lean`), with
  `IsChaseEscapeLaw`, a public copy of the library's rate law (`ChaseEscapeRateLaw`) and of the
  module-private definitions it rests on, so that the Challenge needs only Mathlib.
  `RateLaw.lean` proves `isChaseEscapeLaw_iff`: the copy agrees with the library's.
- **Proofs for each result.**
  - Reductions to library theorems: Theorem 1, Theorems 4 and 9, Proposition 10, and Theorem 5
    (where the link between the process and the finite-set tails is proved here).
  - Substantial new arguments: Corollary 2 (the law of the pruned clock field is the law of the
    branching random walk), Proposition 3, Theorem 6, Corollary 7 and Theorem 8. The library does
    not cover the birth-and-assassination process, nor Galton–Watson trees other than the $d$-ary
    one.

## Definitions and modelling choices

These are representation choices. They do not change what the paper states, except where a later
difference says so.

- **Trees as address sets.** A vertex is an `Address` (a list of positive integers, `[]` being the
  root $\varnothing$), and a locally finite plane tree `T : Tree` is a set of addresses, with
  `Present T u` for $u\in T$. `daryTree d` is the tree in which every vertex has $d$ children.
  `bienaymeLaw ν` is the library's Galton–Watson law on trees.
- **The chase–escape process as a path.** `ChaseEscapePath` is a function of a time $t\ge0$ and a
  vertex to `S`, `I` or `R`. `IsChaseEscapeLaw T λ A μ` says that `μ` is the law of $C(T,A,0)$:
  a probability measure whose restriction to every finite rooted subtree is the law of the
  finite-state chain (`ceFiniteRateLaw`: $S\to I$ at rate $\lambda$ times the number of infected
  neighbours, $I\to R$ at rate equal to the number of recovered neighbours, a recovered vertex
  attached to the root), and under which, for each fixed time $t$ and each vertex $u$ outside `T`,
  $X_t(u)=S$ almost surely. This condition is coordinatewise: it does not say that almost every
  path is susceptible outside `T` at all times simultaneously. Theorem 1, Proposition 3 and
  Theorems 4 and 5 quantify over every such `μ`, so the statements do not assume the coupling;
  existence and uniqueness of `μ` come from the library. Pathwise properties belong to the
  standard realization: for the process started from the root and $\lambda>0$, Theorem 1
  identifies every such `μ` with the law of `couplingPath T 0 c` under $c\sim$ `clockLaw λ`, and
  for every `c` that path is susceptible outside `T` at every time; `μ` itself asserts only the
  coordinatewise condition.
- **The coupling.** `clockLaw λ` gives every vertex an $\mathrm{Exp}(1)$ recovery clock and an
  independent $\mathrm{Exp}(\lambda)$ infection clock. `recoveryWalk x` is $R(u)=x+\sum_{v\in[\![\varnothing,u]\!]}$
  (recovery clocks), `infectionWalk` is $I(u)=\sum_{v\in]\!]\varnothing,u]\!]}$ (infection clocks),
  and `gapWalk` is $W(u)=R(\text{parent of }u)-I(u)$ with $R=0$ above the root. `couplingPath T x c`
  is the process of Theorem 1 with delay $x$: `I` if $I(u)\le t<R(u)$ and `R` if $R(u)\le t$, when
  $u\in T$ and $W\ge0$ on $[\![\varnothing,u]\!]$, and `S` otherwise. Theorem 1 has $x=0$.
- **Counts.** `everInfected X` is the set of vertices that are infected or recovered at some
  integer time, which makes the counts measurable. Its reading as the set of vertices ever
  infected, at any real time $t\ge0$, belongs to the standard realization: in
  `couplingPath T x c` the status of each vertex is `S`, then `I`, then `R` as time grows (a
  phase may be empty), so a vertex infected or recovered at some real time is so at every later
  integer time. For the process started from the root and $\lambda>0$, Theorem 1 then gives the
  counts, under every law satisfying `IsChaseEscapeLaw`, the law of the numbers of vertices
  infected or recovered at some real time in `couplingPath T 0 c` under $c\sim$ `clockLaw λ`.
  `infectedCount` is its `encard`
  (possibly infinite), `generationInfectedCount` its generation-`n` part, and `infectedTail μ n`
  is $P(Z>n)$. `GetsExtinct X` says that at some time no vertex is infected.
- **Killed branching random walks.** `chaseEscapeReproductionLaw ν λ` is the point-process law
  $\sum_{i\le U}\delta_{E-E_i}$ (`sharedShiftLaw`), for $\lambda>0$; for $\lambda\le0$ it is an
  arbitrary probability law (the Dirac mass at the empty litter), which no statement uses. A
  branching random walk is a `ReproductionField` under `fieldLaw L`. `survivors x ω`,
  `survivorCount`, `killedProgeny` are the individuals whose ancestral positions, from `x`, stay
  $\ge0$, their generation-`n` count and their total. `killedTail L x n` is $P_x(Z>n)$, and
  `daryLaw d λ` the law for $\nu=\delta_d$.
- **Parameters.** `criticalRate d` $=2d-1-2\sqrt{d(d-1)}$, `discriminant`, `rhoMinus`, `rhoPlus`
  (equation (2) of the paper), `rhoStar d` $=(1-\lambda_c)/2$, and `subcriticalExponent`
  $=(1-\lambda+\sqrt\Delta)^2/(4(d-1)\lambda)$. `outerBoundary T A` is the set $\partial A$ of
  vertices of `T` outside `A` adjacent to `A`, adjacency being the parent relation.
- **Tilting and renewal.** `tiltedStep L ρ` is the step law of the walk $(S_n)$ under $Q$
  (Section 2.2), `renewalFunction ξ x` the renewal function $R(x)$ of that walk, and
  `undershootTransform ξ ρ` the quantity $Q_0[e^{-\rho S_{\tau_0^-}}]$. Theorem 9 states
  that the tilted step law is a probability measure and uses that instance in the conclusion.
- **The birth-and-assassination process.** The randomness at a label $u$ is a timer $K_u$ and the
  inter-arrival times of a Poisson process $P_u$ (`BAField`, with law `baFieldLaw κ λ`: $K_u\sim\kappa$,
  i.i.d. $\mathrm{Exp}(\lambda)$ inter-arrivals, independent over $u$). `birthTime`, `removalTime`
  and `IsBorn` encode the process, and `baPath` gives it as a path in $\{S,I,R\}^{\mathcal U}$
  (`S` before birth, `I` from birth to removal, `R` afterwards). `BAExtinct` says that at some
  time no individual is alive.
- **The coupling of Theorem 6.** The inputs are a starting point $D_0\sim\kappa$ and, at each
  label, a displacement and the arrival times of $P_u$ (`BACouplingField`, `baCouplingLaw`).
  `walkD`, `walkB`, `walkV'` are $D$, $B$ and $V'=D(\text{parent})-B$, and `baCouplingPath` is $Y$.
- **The killed walk of Corollary 7.** `baWalk` reads, from the inputs of the process, the branching
  random walk with point process $\delta_{K-E_1}+\delta_{K-(E_1+E_2)}+\cdots$ (the children of $u$
  share the shift $K_u$), and `baSurvivors` its individuals killed at $0$. `mgf κ s` is
  $\phi(s)=E[e^{sK}]$.
- **Index conventions.** Labels of $\mathcal U$ are lists of positive integers (`IsLabel`); the
  $k$-th arrival time of a Poisson process is the sum of its first $k$ inter-arrival times.

## Substantive differences

### D1: Corollary 2, delayed process (convention)

- **Paper:** the process $C(T,\{\varnothing\},x)$ with a recovered vertex attached to the root at
  time $x$, for $x\ge0$; Theorem 1 is proved for $x=0$.
- **Formalization:** for $x=0$, Theorem 1 identifies the process. For $x>0$ the process is
  taken to be `couplingPath T x`, the process built as in Theorem 1 with the delay $x$, as in the
  paper's convention; the rate law with a delayed recovered vertex is not formalized.
- **Classification:** formalization choice. **Effect:** the statement for $x>0$ is about the
  coupling process, not about the Markov chain.

### D2: Theorems 4, 9 and Proposition 10 on the $d$-ary tree

- **Paper:** general offspring distribution $\nu$ with moment conditions.
- **Formalization:** $\nu=\delta_d$, $d\ge2$. The moment conditions hold automatically. In
  Theorem 4 (ii) the constant $C_1>0$ is chosen after $d$ and $\lambda$ and before the path law,
  which is no restriction since the rate law is unique. In Theorem 9 (ii) the constant is chosen
  before $x$.
- **Classification:** scope decided by the author. **Effect:** a restriction.

### D3: Theorem 5, $d\ge2$

- **Paper:** $d\ge1$ (Section 1, p. 6).
- **Formalization:** $d\ge2$.
- **Reason:** the constants involve $1/(d-1)$ and $\sqrt{d/(d-1)}$; see correction 1.
- **Classification:** error in the paper (hypothesis). **Effect:** the corrected statement.

### D4: Proposition 3, route

- **Paper:** the almost-sure convergence of a martingale to $0$.
- **Formalization:** the expected number $E[Z_n]$ of survivors of generation $n$ tends to $0$,
  using the library's critical tilted walk, and the prefix-closed survivor sets of the killed walk;
  with Corollary 2 and Theorem 1 this gives almost-sure extinction on almost every tree, for
  every law satisfying `IsChaseEscapeLaw`.
- **Classification:** formalization choice. **Effect:** none on the statement.

### D5: Proposition 3, redundant hypothesis

`hfin : offspringMean ν ≠ ⊤` is kept to follow the paper's setting. It is logically redundant: the
real mean of an infinite-mean law is `0` in Lean, which contradicts `hmean`.

### D6: Theorem 5 (ii), the constant $C_1$

The statement takes $C_1$ as a variable with the hypothesis `hC₁` that it satisfies the conclusion
of Theorem 4 (ii) for every rate law. This is the constant of the paper. It is unique, since a law
satisfying `IsChaseEscapeLaw` exists on every tree, and Theorem 4 (ii) supplies one.

### D7: Unused hypotheses, kept to follow the paper

- `hκ` ($\kappa$ concentrated on $(0,\infty)$) in Theorem 6 and Corollary 7: both results hold for
  every timer law; the hypothesis keeps the paper's domain.
- `hfin` in Proposition 3: see D5.
- `hφ` ($\phi$ finite near $0$) and `hge` ($\lambda\phi(u)/u\ge1$ wherever finite, which makes the
  value attained in `hmin` a minimum) in Theorem 8: the compared declaration `theorem_8` keeps
  both, as the paper's Theorem 8 has them, and its proof uses only the attained point of `hmin`
  (D9).

### D8: Corollary 7, form

The paper says that the process becomes extinct if and only if the killed branching random walk has
finitely many individuals, the walk being implicitly coupled with the process. The Lean statement
makes the coupling explicit: both sides are events on the same inputs $\omega$ (the shift of the
children of $u$ is its timer $K_u$, and their displacements are the arrival times of $P_u$), and
the equivalence holds almost surely. The converse direction uses that the Poisson births do not
explode, which is proved.

### D9: Theorem 8, route

- **Paper:** the minimizer $u_\star$ of $\lambda\phi(u)/u$ satisfies $\tilde\psi'(u_\star)=0$.
- **Formalization:** a first-moment bound. If $\theta>0$ satisfies $\lambda\phi(\theta)/\theta=1$ and
  $\phi(\theta)<\infty$, then $E[\text{number of individuals born}]\le\theta/\lambda$ (the exponential
  weight is lost to the killing), so the process is finite, and extinct, almost surely. This
  argument needs only the attained point of `hmin`.
- **Reason:** the stationarity step fails when the minimizer is an endpoint of the domain of
  $\phi$. Example: $K$ with density proportional to $e^{-k}(1+k)^{-4}$ and
  $\lambda=1/\phi(1)$.
- **Classification:** error in the paper (proof step); the theorem is true as stated.
- **Effect:** none on the compared statement. `theorem_8` keeps all of the paper's hypotheses,
  `hφ` and `hge` included, and is the paper's Theorem 8 (Form: Exact). The argument shows that a
  weaker hypothesis suffices: some $\theta>0$ with $\phi(\theta)<\infty$ and
  $\lambda\phi(\theta)/\theta=1$. That stronger statement is not a declaration of this repository
  and is not in `comparator.json`, so it is not claimed as a compared result.

### D10: Theorem 9, a cited result

Theorem 9 is Theorem 1 of Aïdékon, Hu and Zindy, which the paper cites. Lean states it for the
paper's branching random walk on the $d$-ary tree only. The conclusion includes the instance
`IsProbabilityMeasure (tiltedStep …)`, so the tilted first-generation intensity has total mass one.
The paper's "and $n\ge1$" before an asymptotic as $n\to\infty$ is dropped (correction 6).

### D11: Proposition 10 (i), $n=1$

The paper's bound has the denominator $n\ln(n)^2$, which vanishes at $n=1$ (the bound then reads
$+\infty$). The Lean statement multiplies the denominator out, and is trivially true at $n=1$.

### D12: Laws, counts and measurability

Theorem 1 equates measures on the full product path space, with its product $\sigma$-algebra;
for every `c`, the path `couplingPath T 0 c` is susceptible outside the tree at every time, while
a law satisfying `IsChaseEscapeLaw` makes vertices outside the tree susceptible almost surely at
each fixed time (see "Definitions and modelling choices"). Corollary 2 and Theorem 6 are stated
on measurable preimages, for every subset of the
count space $\mathbb N_\infty$ in Corollary 2 and for every measurable set of paths in Theorem 6.
Counts are made at integer times (see "Definitions and modelling choices"). `GetsExtinct` is stated
for the real-time process, and Proposition 3 is proved for it almost surely. Since it quantifies
over all real times, `GetsExtinct` need not be an event of the product $\sigma$-algebra; "almost
surely" means here, as `∀ᵐ` does in Mathlib, that its complement has outer measure $0$.
**Classification:** formalization choice. **Effect:** none.

### Errors in cited works

No error in a work cited by the paper was recorded within the reviewed scope.

## Corrections to the paper

The corrections below were found by formalizing and auditing, and each was confirmed by a Claude
Sonnet agent that checked it against the paper's source. None changes a formalized statement beyond the scope choices above. Whether and how they are
published is the author's decision. Page numbers are those of arXiv v2.

1. **Theorem 5** (Section 1, p. 6) **and the conjecture of Section 2.4** (p. 14): "$d\ge1$" should
   be $d\ge2$, since the constants involve $1/(d-1)$ (D3).
2. **Proof of Theorem 5 (ii)** (Section 2.3, p. 13): the density prefactor $\lambda d/(d+1)$ should
   be $\lambda d/(1+\lambda)$, so that the total mass is $1$. The constant of the theorem, as
   formalized, is correct: in the singleton case $A=\{\varnothing\}$ it gives
   $(\lambda/\sqrt\Delta)\,d\,[(\rho_-+\lambda)^{-1}-(\rho_++\lambda)^{-1}]=1$.
3. **Proof of Theorem 8** (Section 3, p. 14): the stationarity step $\tilde\psi'(u_\star)=0$ fails
   when the minimizer is an endpoint of the domain of $\phi$ (D9). The theorem holds, by the
   first-moment bound. The last sentence of the proof is truncated ("… killed at the barrier $0$
   is almost surely finite").
4. **Section 1, p. 7:** the birth-and-assassination process is Markov on $\{S,I,R\}^{\mathcal U}$
   only when $K_\varnothing$ is exponential. Nothing in the paper's results uses this.
5. **Proof of Proposition 10 (ii)** (Section 4, p. 16): the bound $e^{\rho_-x-\rho_+L}$ should be
   $e^{\rho_+x-\rho_+L}$, and in the next line $e^{\rho_-x}n^{-\rho_+/\rho_-}$ should be
   $e^{\rho_+x}n^{-\rho_+/\rho_-}$.
6. **Proposition 10 (i)** (p. 11): for $n=1$ the denominator $n\ln(n)^2$ vanishes (D11). In
   **Theorem 9 (ii)** (p. 10), "and $n\ge1$" before an asymptotic as $n\to\infty$ is meaningless.
7. **Typos on p. 7:** the labels "n1, n2" should be $u_1,u_2$; "for every $k\ge0$" should be
   $k\ge1$; "$u\in\mathcal T$" should be $u\in\mathcal U$; "individuel" should be "individual".

## Verification and assumptions

All items concern commit `7ef8547` (December 2026), with Lean `v4.35.0`, Mathlib `56a0058…` and
random-trees-lean `v1.0.1` (`3fe0ebb…`), pinned in `lake-manifest.json`; later commits change
only documentation and metadata. The same checks had passed on the repository's first commit,
`b33f37f` (the official preflight on `c0b51f5`, with the same Lean sources). `7ef8547` revised the
docstrings of `Defs.lean` and `Challenge.lean`, with no declaration change. The CI workflow
builds the project and checks the axioms of the 14 statements on each push; it passed on
`7ef8547`.

- **Axioms:** the axiom closure of each of the 14 statements is `propext`, `Classical.choice` and
  `Quot.sound`, with no `sorryAx`. **passed**
- **Semantic dependencies:** the statements rest on `IsChaseEscapeLaw`, `clockLaw`,
  `couplingPath` (`recoveryWalk`, `infectionWalk`, `gapWalk`, `GapNonneg`), `infectedCount`,
  `generationInfectedCount`, `infectedTail`, `GetsExtinct`, `criticalRate`, `discriminant`,
  `rhoMinus`, `rhoPlus`, `rhoStar`, `subcriticalExponent`, `daryTree`, `outerBoundary`,
  `chaseEscapeReproductionLaw`, `survivors`, `killedProgeny`, `killedTail`, `tiltedStep`,
  `renewalFunction`, `undershootTransform`, `baFieldLaw`, `baPath`, `BAExtinct`, `baCouplingLaw`,
  `baCouplingPath`, `baSurvivors` and `mgf` (`Defs.lean`), and on the library's `Tree`,
  `bienaymeLaw`, `fieldLaw`, `sharedShiftLaw`, `offspringMean` and the quantities `tiltedStepLaw`
  and `stoppedRenewal` behind `tiltedStep` and `renewalFunction`. The conventions that differ from
  the paper are listed under "Definitions and modelling choices".
- **Statement preservation:**
  - *Approval:* the author approved all 14 statements before the proofs started, after four
    statement audits (one by a Claude Sonnet agent for each half of the statements, one by
    GPT-6.2 Sol, one by GPT-6.3 Astra) and four blind read-backs by Claude Sonnet agents. Astra
    worked blind, from the paper's source and the elaborated statements. None found a
    mismatch; their notes (the shared constant in Theorem 5 (ii), the delay in Corollary 2, the
    integer-time counts, the endpoint in Proposition 10 (i), and the minimizer in Theorem 8) are
    recorded above.
  - *Freeze:* the statements, the definitions, the Challenge and `comparator.json` were frozen
    before the proofs, and checked byte for byte at each merge of a proof, together with the
    axioms. The docstrings of `Defs.lean` and `Challenge.lean` were revised after the proofs; a
    check against the freeze record then found every frozen declaration (types and definition
    values) unchanged.
  - *Replay by outsiders:* the freeze records are not in the repository, so outsiders cannot
    currently replay the byte-for-byte checks. **passed (internal)**
- **Source-fidelity review:** the audits above found 5 (Sol) and 6 (Astra) statements matching
  exactly and the others matching with a note, none mismatching. Every proof was re-audited by a
  model of a different family from its author: Claude Sonnet re-audits of the Kimi-written proofs,
  and Kimi re-audits of the Sol-written proofs. All were found sound. **passed**
- **Comparator:** run locally with `scripts/local_compare.py`; this is **not an official Palomar
  report**.
  - Configuration `comparator.json`: the 14 theorems, 19 construction facts (extracted `_proof_N`
    lemmas and a few named lemmas such as `measurable_ceLastConfig`, `position_nil` and
    `position_cons`), and one definition hole, `BGW.BranchingRandomWalk.position`, pinned by
    `position_nil` and `position_cons`.
  - Permitted axioms: `propext`, `Quot.sound` and `Classical.choice`. NanoDa enabled.
  - `Challenge.lean` (924 lines) imports only Mathlib.
  - Outcome: statements and reachable constants match; only permitted axioms occur.
  - **passed (local)**
- **Kernel replay:** `leanchecker` and NanoDa ran on the Solution export with no error output.
  **passed**.
- **Official Palomar full preflight** (pipeline `e54accd`, profile `palomar-standard-v1`), run by
  the submitter on commit `7ef8547`, and distinct from Palomar's own verification of a submitted
  commit: Comparator accepted the Solution; con-ron accepted 67839 declarations and NanoDa
  accepted the export. One advisory warning: the Challenge exceeds the preferred review size of
  32 KiB and 300 lines. **passed**

Building and kernel checking show that the Lean statements are proved from the listed axioms.
They do not show that the statements say what the paper says, and a Challenge and a Solution can
share a misreading of the paper. That is why the statement audits and the author's approval matter.
Where a library theorem replaces the paper's argument, Lean does not check the paper's written
proof; the proof slips listed under "Corrections to the paper" were found by reading the paper and
by the audits, not by Lean, and a different Lean proof does not repair them.

## How the formalization was produced

**Human decisions.** Igor Kortchemski, the paper's author, made the following decisions: the scope
(every numbered result, Theorem 9 included, restricted as described above; the conjecture and
the remarks excluded); the use of random-trees-lean `v1.0.1`; the encodings of the statements,
including the convention for Corollary 2 with $x>0$; and the approval of all 14 statements before
the proofs started.

**AI assistance, by role:**

- *Coordination, definitions, statement drafting and integration:* Claude Opus 5.5 (Anthropic), in
  Claude Code.
- *Comparator Challenge:* Claude Opus 5.5, in a subagent.
- *Lean proofs:* Kimi K3.1 Pro (Moonshot AI) for Theorems 1, 4 and 9 and Proposition 10;
  GPT-6.2 Sol (OpenAI) for Corollary 2, Proposition 3, Theorems 5, 6 and 8 and Corollary 7.
- *Statement audits and read-backs:* Claude Sonnet, GPT-6.2 Sol and GPT-6.3 Astra (OpenAI).
- *Proof re-audits:* Claude Sonnet (for Kimi's proofs) and Kimi K3.1 Pro (for Sol's).
- *Audit of the corrections:* Claude Sonnet.
- *This report:* Claude Sonnet 5.5.

No transcripts are included. The Lean kernel checks the proofs; no human line-by-line review of
the proofs is claimed.

## Unresolved coverage or correspondence obligations

No coverage obligation remains: all 14 statements are proved. What remains open:

1. **The written proofs.** Where a library theorem replaces the paper's argument, the written proof
   is not checked by Lean. The slips found are listed under "Corrections to the paper".
2. **Palomar registry:** this repository is not registered in the Palomar registry at this
   commit.
