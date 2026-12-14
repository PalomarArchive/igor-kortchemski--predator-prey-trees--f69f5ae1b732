/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PredatorPreyTrees.Defs
import all BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxFoundation

/-!
# The chase--escape law of this project and that of `random-trees-lean`

`IsChaseEscapeLaw` repeats `BGW.BranchingRandomWalk.ChaseEscapeRateLaw` under public names; the
two predicates are equivalent, so the library's results on the chase--escape process apply.
-/

@[expose] public section

namespace PredatorPreyTrees

open MeasureTheory BGW.LocallyFinite BGW.BranchingRandomWalk

private theorem ceFiniteRateLaw_eq_aux (T : Tree) (lam : ℝ) (A U : Finset Address) :
    ceFiniteRateLaw T lam A U = chaseEscapeFiniteRateLaw T lam A U := rfl

/-- The finite-subtree chain law of this project is that of the library. -/
theorem ceFiniteRateLaw_eq (T : Tree) (lam : ℝ) (A U : Finset Address) :
    ceFiniteRateLaw T lam A U = chaseEscapeFiniteRateLaw T lam A U :=
  ceFiniteRateLaw_eq_aux T lam A U

/-- `IsChaseEscapeLaw` is the library's `ChaseEscapeRateLaw`. -/
theorem isChaseEscapeLaw_iff (T : Tree) (lam : ℝ) (A : Finset Address)
    (μ : Measure ChaseEscapePath) : IsChaseEscapeLaw T lam A μ ↔ ChaseEscapeRateLaw T lam A μ := by
  unfold IsChaseEscapeLaw ChaseEscapeRateLaw
  simp only [ceFiniteRateLaw_eq]

end PredatorPreyTrees
