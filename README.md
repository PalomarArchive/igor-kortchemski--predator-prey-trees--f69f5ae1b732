# Predator-prey dynamics on infinite trees: a branching random walk approach

[![CI](https://github.com/igor-kortchemski/predator-prey-trees/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/igor-kortchemski/predator-prey-trees/actions/workflows/lean_action_ci.yml?query=branch%3Amain)

Three checks passed in December 2026 on commit `7ef8547`: a local run of the Comparator tools
(statement comparison, axiom check, `leanchecker` and NanoDa replay, with
`scripts/local_compare.py`), the CI build and axiom check, and the official Palomar full preflight
(Comparator, con-ron and NanoDa), run by the submitter and distinct from Palomar's own
verification of a submitted commit. Later commits change only documentation and metadata. The
same checks had passed on the first commit, `b33f37f` (the preflight on `c0b51f5`, with the same
Lean sources); `7ef8547` revised the docstrings of two Lean files, with no declaration change.
The CI badge above shows the build of the current `main`.

Lean 4 formalization of *Predator-prey dynamics on infinite trees: a branching random walk
approach* by Igor Kortchemski ([arXiv:1312.4933v2](https://arxiv.org/abs/1312.4933v2)), published in
*J. Theoret. Probab.* 29 (2016), 1027–1046,
[doi:10.1007/s10959-015-0603-2](https://doi.org/10.1007/s10959-015-0603-2), with the same
numbering of results. **Every numbered result of the paper is proved, Theorems 4 and 9 and Proposition 10 for the
$d$-ary tree and Theorem 5 for $d\ge2$: Theorems 1, 4, 5, 6, 8 and 9, Corollaries 2 and 7,
Propositions 3 and 10 (14 Lean statements, since Theorems 4, 5, 9 and Proposition 10 have two parts). The proofs use only the axioms `propext`, `Classical.choice` and
`Quot.sound`, with no `sorry` outside the Challenge.** Links:
[statements](PredatorPreyTrees/Statements.lean) · [correspondence record](FORMALIZATION_REPORT.md) ·
[verification](#verify).

## Main results

In the chase–escape process on a tree $T$ with infection intensity $\lambda$, infected vertices infect
susceptible neighbours at rate $\lambda$ and recovered vertices make infected neighbours recover at
rate $1$. $Z$ is the total number of vertices ever infected, $\lambda_c=2d-1-2\sqrt{d(d-1)}$,
$\Delta=\lambda^2-2\lambda(2d-1)+1$ and $\rho_\pm=(1-\lambda\pm\sqrt\Delta)/2$. Theorems 4, 9 and
Proposition 10 are stated for the $d$-ary tree, $d\ge2$. $V$ is the branching random walk with point
process $\sum_{i\le U}\delta_{E-E_i}$, $E\sim\mathrm{Exp}(1)$, $E_i\sim\mathrm{Exp}(\lambda)$, killed at $0$.

| Paper | Lean | Statement |
| --- | --- | --- |
| Theorem 1 (p. 3) | [`theorem_1`](PredatorPreyTrees/Statements.lean#L52) | on every tree, the chase–escape process from the root has the law of the process built from two branching random walks $R$ (recovery times) and $I$ (infection times) |
| Corollary 2 (p. 4) | [`corollary_2`](PredatorPreyTrees/Statements.lean#L66) | on a Galton–Watson tree, the number of infected vertices of each generation, and in total, has the law of $Z_n$ and $Z$ for $V$ killed at $0$ and started at $x\ge0$ |
| Proposition 3 (p. 5) | [`proposition_3`](PredatorPreyTrees/Statements.lean#L80) | for mean offspring $d>1$ and $\lambda=\lambda_c$, the process gets extinct almost surely, for almost every tree |
| Theorem 4 (i) (p. 5) | [`theorem_4_i`](PredatorPreyTrees/Statements.lean#L92) | $\lambda=\lambda_c$: $P(Z>n)\sim\big(1+\sqrt{d/(d-1)}\big)/(n\ln(n)^2)$ |
| Theorem 4 (ii) (p. 5) | [`theorem_4_ii`](PredatorPreyTrees/Statements.lean#L100) | $\lambda<\lambda_c$: $P(Z>n)\sim C_1n^{-(1-\lambda+\sqrt\Delta)^2/(4(d-1)\lambda)}$ for some $C_1>0$ |
| Theorem 5 (i) (p. 6) | [`theorem_5_i`](PredatorPreyTrees/Statements.lean#L113) | $d\ge2$, $A$ finite connected containing the root, $\lambda=\lambda_c$: $P(Z_A>n)\sim\big(1+\sqrt{d/(d-1)}\big)\sum_{u\in\partial A}\frac{\lvert u\rvert}{d(d-\sqrt{d(d-1)})^{\lvert u\rvert-1}}\cdot\frac1{n\ln(n)^2}$ |
| Theorem 5 (ii) (p. 6) | [`theorem_5_ii`](PredatorPreyTrees/Statements.lean#L128) | $\lambda<\lambda_c$: $P(Z_A>n)\sim C_1\frac\lambda{\sqrt\Delta}\sum_{u\in\partial A}\big((\rho_-+\lambda)^{-\lvert u\rvert}-(\rho_++\lambda)^{-\lvert u\rvert}\big)n^{-(1-\lambda+\sqrt\Delta)^2/(4(d-1)\lambda)}$, with the $C_1$ of Theorem 4 (ii) |
| Theorem 6 (p. 7) | [`theorem_6`](PredatorPreyTrees/Statements.lean#L199) | the birth-and-assassination process has the same law as the process built from the branching random walks $D$ (timers) and $B$ (births) |
| Corollary 7 (p. 7) | [`corollary_7`](PredatorPreyTrees/Statements.lean#L211) | almost surely, the process becomes extinct if and only if a killed branching random walk has finitely many individuals |
| Theorem 8 (p. 8) | [`theorem_8`](PredatorPreyTrees/Statements.lean#L220) | if $\phi(s)=E[e^{sK_\varnothing}]$ is finite near $0$ and $\min_{u>0}\lambda\phi(u)/u=1$, the process is stable: almost surely it becomes extinct |
| Theorem 9 (i) (p. 10) | [`theorem_9_i`](PredatorPreyTrees/Statements.lean#L153) | (Aïdékon–Hu–Zindy) $\lambda=\lambda_c$, $x\ge0$: $P_x(Z>n)\sim\frac1{d-1}R(x)e^{\rho_\star x}\big(Q_0[e^{-\rho_\star S_{\tau_0^-}}]-1\big)\frac1{n\ln(n)^2}$ |
| Theorem 9 (ii) (p. 10) | [`theorem_9_ii`](PredatorPreyTrees/Statements.lean#L165) | (Aïdékon–Hu–Zindy) $\lambda<\lambda_c$: $P_x(Z>n)\sim C_1R(x)e^{\rho_+x}n^{-\rho_+/\rho_-}$ |
| Proposition 10 (i) (p. 11) | [`proposition_10_i`](PredatorPreyTrees/Statements.lean#L178) | $\lambda=\lambda_c$: $P_x(Z>n)\le C_2(x+1)e^{\rho_\star x}/(n\ln(n)^2)$ for $x\ge0$, $n\ge1$ |
| Proposition 10 (ii) (p. 11) | [`proposition_10_ii`](PredatorPreyTrees/Statements.lean#L186) | $\lambda<\lambda_c$: $P_x(Z>n)\le C_2e^{\rho_+x}n^{-\rho_+/\rho_-}$ for $x\ge0$, $n\ge1$ |

Theorem 5 is stated for $d\ge2$ (the paper prints $d\ge1$). Theorem 9 is Theorem 1 of Aïdékon, Hu
and Zindy, stated only for the paper's branching random walk. In Corollary 2 with $x>0$, the delayed
process is taken to be the process of Theorem 1 with delay $x$, as in the paper's convention.
Corollary 7 is an almost-sure equivalence on the inputs of the process. Four hypotheses of the paper
are kept in the compared statements although the proofs do not use them: `hκ` in Theorem 6 and
Corollary 7, `hfin` in Proposition 3, and `hφ` and `hge` in Theorem 8. In particular `theorem_8`
keeps both the finiteness of $\phi$ near $0$ and the lower bound $\lambda\phi(u)/u\ge1$ that makes
the attained value a minimum. Its proof argument needs only a point $\theta>0$ with
$\phi(\theta)<\infty$ and $\lambda\phi(\theta)/\theta=1$, but no declaration states that
stronger result and it is not compared, so it is not claimed here.
`IsChaseEscapeLaw` specifies the law of the process by its restrictions to finite subtrees and,
for each fixed time and each vertex outside the tree, susceptibility almost surely; pathwise
readings (vertices outside the tree susceptible at every time, $Z$ as the number of vertices
infected or recovered at some real time) hold in the realization of Theorem 1 of the process
started from the root ($\lambda>0$), and by Theorem 1 the counts, made at integer times, have
under every law satisfying `IsChaseEscapeLaw` the law of the same counts in that realization (see
the report's "Definitions and modelling choices"). The conjecture of Section 2.4 and the remarks
are not formalized. The paper's corrections, none of which
changes a formalized statement beyond these scope choices, are in the report's
[Corrections to the paper](FORMALIZATION_REPORT.md#corrections-to-the-paper): the constant
$\lambda d/(d+1)$ in the proof of Theorem 5 (ii) should be $\lambda d/(1+\lambda)$, the proof of
Theorem 8 fails when the minimizer is an endpoint of the domain of $\phi$, and a few smaller points.
The [correspondence record](FORMALIZATION_REPORT.md) maps every result to Lean and lists the
encodings and proof-route differences.

## Where to start

- [Challenge.lean](Challenge.lean): the 14 statements with every definition they reach, importing
  only Mathlib. Its `sorry`s are deliberate holes, filled by [Solution.lean](Solution.lean): the 14
  statements, construction facts used inside definitions, and `BGW.BranchingRandomWalk.position`,
  a definition hole pinned by the compared lemmas `position_nil` and `position_cons`.
- [Statements.lean](PredatorPreyTrees/Statements.lean), with the definitions of
  [Defs.lean](PredatorPreyTrees/Defs.lean). `IsChaseEscapeLaw` is a public copy of the library's
  chase–escape rate law, and [RateLaw.lean](PredatorPreyTrees/RateLaw.lean) proves that the two agree.
- [Proofs/](PredatorPreyTrees/Proofs): one or more modules per result (`Theorem1.lean`,
  `Corollary2.lean`, …).
- [random-trees-lean](https://github.com/igor-kortchemski/random-trees-lean) (v1.0.1, a Lake
  dependency): trees, branching random walks, the chase–escape process and the asymptotics for
  killed branching random walks on the $d$-ary tree, in its own encoding.

## Verify

The project pins Lean `v4.35.0`, Mathlib `v4.35.0` (commit `56a005855ea17e0b0958f73ec801ae140b0a1679`)
and random-trees-lean `v1.0.1` (commit `3fe0ebb65a83f140bcdc288df6a00d659476cba3`); all
dependencies are locked in [lake-manifest.json](lake-manifest.json). Install Lean with the
[official guide](https://leanprover-community.github.io/install/project.html), then run:

```bash
git clone https://github.com/igor-kortchemski/predator-prey-trees.git
cd predator-prey-trees
lake exe cache get
lake build PredatorPreyTrees Solution
```

Do not run `lake update`. To print the axioms of the 14 results (each should list only `propext`,
`Classical.choice` and `Quot.sound`):

```bash
{ echo 'import PredatorPreyTrees'
  printf '#print axioms PredatorPreyTrees.%s\n' theorem_1 corollary_2 proposition_3 theorem_4_i \
    theorem_4_ii theorem_5_i theorem_5_ii theorem_9_i theorem_9_ii proposition_10_i \
    proposition_10_ii theorem_6 corollary_7 theorem_8; } > ../axioms.lean
lake env lean ../axioms.lean
```

To compare the Challenge with the Solution, run `python3 -I scripts/local_compare.py ../compare-out`
from the clone. The output folder (a relative path is taken from the current directory) must lie
outside the checkout and be new or empty. The script builds `Challenge` and `Solution`, exports
both with the toolchain's `leanexport`, checks that the declarations of
[comparator.json](comparator.json) match and use only the permitted axioms, replays the Solution
in `leanchecker` and NanoDa, and writes logs and `result.json` there. It runs without the Linux
sandbox of `lake comparator` and is not an official Palomar report. The
[CI workflow](.github/workflows/lean_action_ci.yml) runs the build above, elaborates the
Challenge and checks the axioms of the 14 declarations that state the results; it does not run
Comparator. To browse the code, open the cloned folder in VS Code with the Lean 4 extension.

## How it was made

The formalization was produced with AI assistance under the direction of Igor Kortchemski, the
author of the paper, who set the scope and approved the 14 statements before any proof was written.
Claude Code with Claude Opus 5.5 coordinated, drafted the definitions and statements, wrote the
Challenge with a Claude Opus subagent, and integrated the work. Kimi K3.1 Pro wrote the proofs of
Theorems 1, 4 and 9 and Proposition 10, and GPT-6.2 Sol those of Corollary 2, Proposition 3,
Theorems 5, 6 and 8 and Corollary 7. Claude Sonnet, GPT-6.2 Sol and GPT-6.3 Astra audited the
statements, Astra blind from the paper's source and the elaborated statements, and Claude
Sonnet agents read four groups of statements back blind. Every proof was re-audited by a reviewer
from a different model family than its author. The statements were then frozen and checked byte for
byte at each merge. The Lean kernel checks the proofs; no human line-by-line review of the proofs is
claimed.

## License and citation

The Lean code is licensed under [Apache-2.0](LICENSE). The license does not cover the paper,
which is not redistributed here. Maintainer: Igor Kortchemski. To cite the mathematics, cite the
paper; to cite this formalization, see [CITATION.cff](CITATION.cff) and give the commit used.
Report problems or propose changes through the
[issue tracker](https://github.com/igor-kortchemski/predator-prey-trees/issues) or a pull
request, keeping the pinned versions and the statements unchanged.
