/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PredatorPreyTrees.RateLaw
public import BGW.BranchingRandomWalk.ChaseEscapeCTMC
public import BGW.BranchingRandomWalk.ChaseEscapeCTMCAux
public import BGW.BranchingRandomWalk.DaryInitialSets
public import Mathlib.Data.Set.Card.Arithmetic

/-!
The disjoint boundary decomposition of the infected set.
The survival proof generalizes the binary argument in BGW's `ChaseEscapeCTMCAuxSurvival`.
-/

@[expose] public section

open Function MeasureTheory
open scoped Classical ENNReal BigOperators

namespace PredatorPreyTrees.Theorem5

open BGW.LocallyFinite BGW.BranchingRandomWalk

/-- Presence in the deterministic tree is the one-based address condition. -/
theorem present_daryTree (d : ℕ) (u : Address) :
    Present (daryTree d) u ↔ IsDaryAddress d u := by
  induction u with
  | nil => simp [Present, IsDaryAddress]
  | cons j u ih =>
    by_cases hj : 1 ≤ j ∧ j ≤ d
    · simpa [Present, daryTree, child_prune, hj, hj.1, hj.2, IsDaryAddress] using ih
    · constructor
      · intro h
        exact (hj ⟨h.1, h.2.1⟩).elim
      · intro h
        exact (hj (h j (by simp))).elim

/-- Boundary membership expressed by a parent in the initial set and a valid child label. -/
theorem mem_boundary {d : ℕ} {A : Finset Address} {u : Address} :
    u ∈ criticalDaryBoundary d A ↔
      u ∉ A ∧ ∃ a ∈ A, ∃ j ∈ Finset.Icc 1 d, a ++ [j] = u := by
  classical
  simp only [criticalDaryBoundary, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_image]
  exact and_comm

/-- The project and library boundaries agree for connected initial sets. -/
theorem boundary_eq (d : ℕ) (A : Finset Address)
    (hpresent : ∀ u ∈ A, Present (daryTree d) u) (hconn : ∀ u ∈ A, u.dropLast ∈ A) :
    outerBoundary (daryTree d) A = (criticalDaryBoundary d A : Set Address) := by
  classical
  ext u
  change (_ ∧ _ ∧ _) ↔ u ∈ criticalDaryBoundary d A
  rw [mem_boundary]
  constructor
  · rintro ⟨hu, hnot, v, hv, h | h⟩
    · obtain ⟨a, j, rfl⟩ := (by
        induction u using List.reverseRecOn with
        | nil => exact (h.1 rfl).elim
        | append_singleton a j _ => exact ⟨a, j, rfl⟩ : ∃ a j, u = a ++ [j])
      have ha : a ∈ A := by
        rw [← h.2] at hv
        simpa using hv
      have hj := (present_daryTree d _).mp hu j (by simp)
      exact ⟨hnot, a, ha, j, Finset.mem_Icc.mpr hj, rfl⟩
    · exact (hnot (h.2 ▸ hconn v hv)).elim
  · rintro ⟨hnot, a, ha, j, hj, rfl⟩
    refine ⟨(present_daryTree d _).mpr ?_, hnot, a, ha, Or.inl ⟨by simp, by simp⟩⟩
    simpa [IsDaryAddress, List.mem_append, forall_and, or_imp, and_comm,
      (Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2] using
      (present_daryTree d a).mp (hpresent a ha)

/-- Both tail observables use the same integer-time samples and extended count. -/
theorem infectedTail_eq (μ : Measure ChaseEscapePath) (n : ℕ) :
    infectedTail μ n = chaseEscapeFiniteSetCTMCTail μ n := by
  unfold infectedTail chaseEscapeFiniteSetCTMCTail
  congr 2
  ext X
  change (n : ℕ∞) < infectedCount X ↔
    (n : ℝ≥0∞) < ENat.toENNReal (infectedCount X)
  exact_mod_cast Iff.rfl

/-- Every prefix of an initial address is initially infected. -/
theorem mem_of_prefix_of_dropLast {A : Finset Address}
    (hclosed : ∀ u ∈ A, u.dropLast ∈ A) {a b : Address} (ha : a ∈ A)
    (hb : b <+: a) : b ∈ A := by
  obtain ⟨t, rfl⟩ := hb
  induction t using List.reverseRecOn with
  | nil => simpa using ha
  | append_singleton t j ih =>
    apply ih
    have hd := hclosed (b ++ t ++ [j]) (by simpa only [List.append_assoc] using ha)
    simpa using hd

/-- The parent of an external boundary address belongs to the initial set. -/
theorem boundary_dropLast {d : ℕ} {A : Finset Address} (b : ↥(criticalDaryBoundary d A)) :
    b.1.dropLast ∈ A := by
  obtain ⟨_, a, ha, j, _, h⟩ := mem_boundary.mp b.2
  rw [← h]
  simpa using ha

/-- Each boundary address has positive depth. -/
theorem boundary_length_pos {d : ℕ} {A : Finset Address} {u : Address}
    (hu : u ∈ criticalDaryBoundary d A) : 0 < u.length := by
  obtain ⟨_, a, _, j, _, rfl⟩ := mem_boundary.mp hu
  simp

/-- Every proper prefix of a boundary address belongs to the initial set. -/
theorem boundary_take_mem {d : ℕ} {A : Finset Address}
    (hconn : ∀ u ∈ A, u.dropLast ∈ A) (b : ↥(criticalDaryBoundary d A))
    (k : Fin b.1.length) : b.1.take k.val ∈ A := by
  apply mem_of_prefix_of_dropLast hconn (boundary_dropLast b)
  rw [List.dropLast_eq_take, List.take_isPrefix_take]
  omega

/-- A descendant of a boundary address cannot be initially infected. -/
theorem boundary_append_ne {d : ℕ} {A : Finset Address}
    (hclosed : ∀ u ∈ A, u.dropLast ∈ A) {a : Address} (ha : a ∈ A)
    (b : ↥(criticalDaryBoundary d A)) (v : Address) : b.1 ++ v ≠ a := by
  intro heq
  have hbA : b.1 ∈ A := mem_of_prefix_of_dropLast
    hclosed ha ⟨v, heq⟩
  exact (Finset.mem_sdiff.mp b.2).2 hbA

/-- The descendant address determines the boundary branch uniquely. -/
theorem boundary_append_inj {d : ℕ} {A : Finset Address}
    (hclosed : ∀ u ∈ A, u.dropLast ∈ A) (b b' : ↥(criticalDaryBoundary d A)) (v v' : Address)
    (heq : b.1 ++ v = b'.1 ++ v') : b = b' := by
  have key (b b' : ↥(criticalDaryBoundary d A)) (hp : b.1 <+: b'.1) : b = b' := by
    by_contra hne
    obtain ⟨w, hw⟩ := hp
    have hwne : w ≠ [] := by
      intro hw0
      apply hne
      apply Subtype.ext
      simpa [hw0] using hw
    have hpdrop : b.1 <+: b'.1.dropLast := by
      refine ⟨w.dropLast, ?_⟩
      rw [← hw]
      simp [hwne]
    have hbA := mem_of_prefix_of_dropLast
      hclosed (boundary_dropLast b') hpdrop
    exact (Finset.mem_sdiff.mp b.2).2 hbA
  rcases le_total b.1.length b'.1.length with hlen | hlen
  · apply key b b'
    rw [List.prefix_iff_eq_take]
    have ht := congrArg (List.take b.1.length) heq
    simpa [List.take_append, hlen] using ht
  · symm
    apply key b' b
    rw [List.prefix_iff_eq_take]
    have ht := congrArg (List.take b'.1.length) heq.symm
    simpa [List.take_append, hlen] using ht

/-- Branch reproduction has the parent recovery clock as its shared shift. -/
def reproduction (d : ℕ) (c : Address → ℝ × ℝ) (u : Address) : Reproduction :=
  (d, fun j => (c u).1 - (c (u ++ [j + 1])).2)

/-- The tree generated by the clock reproduction field has constant offspring count. -/
theorem tree_reproduction (d : ℕ) (c : Address → ℝ × ℝ) (b : Address) :
    BGW.BranchingRandomWalk.tree (fun v => reproduction d c (b ++ v)) = daryTree d := rfl

/-- The infection clock accumulates from zero at the parent of a boundary vertex. -/
private theorem infection_boundary {A : Finset Address} {a : Address} {j : ℕ}
    (ha : a ∈ A) (hb : a ++ [j] ∉ A) (c : Address → ℝ × ℝ) :
    chaseEscapeInfectionTime A c (a ++ [j]) = (c (a ++ [j])).2 := by
  have hinit (u : Address) (hu : u ∈ A) : chaseEscapeInfectionTime A c u = 0 := by
    induction u using List.reverseRecOn with
    | nil => simp [chaseEscapeInfectionTime]
    | append_singleton v k ih =>
      simp only [chaseEscapeInfectionTime, List.reverseRecOn_concat, hu, ite_true]
  let F : Address → ℕ → ℝ → ℝ := fun v j ih =>
    if v ++ [j] ∈ A then 0 else ih + (c (v ++ [j])).2
  have hrec : List.reverseRecOn (a ++ [j]) (0 : ℝ) F =
      F a j (List.reverseRecOn a (0 : ℝ) F) := List.reverseRecOn_concat j a (0 : ℝ) F
  have h0 := hinit a ha
  unfold chaseEscapeInfectionTime at h0
  change List.reverseRecOn a (0 : ℝ) F = (0 : ℝ) at h0
  change List.reverseRecOn (a ++ [j]) (0 : ℝ) F = (c (a ++ [j])).2
  calc
    _ = F a j (List.reverseRecOn a (0 : ℝ) F) := hrec
    _ = _ := by simp [F, hb, h0]

/-- Appending a child adds exactly the recovery clock at its parent. -/
private theorem recovery_append_singleton (u : Address) (j : ℕ) (c : Address → ℝ) :
    chaseEscapeBoundaryRecoveryTime (u ++ [j]) c = chaseEscapeBoundaryRecoveryTime u c + c u := by
  unfold chaseEscapeBoundaryRecoveryTime
  rw [List.length_append, List.length_singleton, Fin.sum_univ_castSucc]
  simp [List.take_append_of_le_length, Nat.le_of_lt]

/-- The position below the boundary is recovery time minus infection time. -/
private theorem position_add_infection_boundary {d : ℕ} {A : Finset Address} {a : Address} {j : ℕ}
    (ha : a ∈ A) (hb : a ++ [j] ∉ A)
    (hclosed : ∀ u ∈ A, u.dropLast ∈ A) (c : Address → ℝ × ℝ) (v : Address)
    (hv : ∀ k ∈ v, 0 < k) :
    position (chaseEscapeBoundaryRecoveryTime (a ++ [j]) (fun u => (c u).1) - (c (a ++ [j])).2)
        (fun w => reproduction d c ((a ++ [j]) ++ w)) v +
      chaseEscapeInfectionTime A c ((a ++ [j]) ++ v) =
        chaseEscapeBoundaryRecoveryTime ((a ++ [j]) ++ v) (fun u => (c u).1) := by
  induction v using List.reverseRecOn with
  | nil =>
    simp only [List.append_nil, position_nil, infection_boundary ha hb]
    ring
  | append_singleton w k ih =>
    have hk : 0 < k := hv k (by simp)
    have hw : ∀ i ∈ w, 0 < i := fun i hi => hv i (by simp [hi])
    have hnot : (a ++ [j]) ++ (w ++ [k]) ∉ A := by
      intro hmem
      exact hb (mem_of_prefix_of_dropLast hclosed hmem
        ⟨w ++ [k], rfl⟩)
    have haddr : (a ++ [j]) ++ (w ++ [k]) = ((a ++ [j]) ++ w) ++ [k] := by
      simp only [List.append_assoc]
    have hnot' : ((a ++ [j]) ++ w) ++ [k] ∉ A := by rwa [← haddr]
    have hI : chaseEscapeInfectionTime A c ((a ++ [j]) ++ (w ++ [k])) =
        chaseEscapeInfectionTime A c ((a ++ [j]) ++ w) +
          (c ((a ++ [j]) ++ (w ++ [k]))).2 := by
      simp only [chaseEscapeInfectionTime, haddr]
      rw [List.reverseRecOn_concat]
      simp only [hnot', ite_false]
    rw [ChaseEscapeCTMCAux.position_append_singleton, hI, haddr]
    rw [recovery_append_singleton ((a ++ [j]) ++ w) k (fun u => (c u).1)]
    simp only [reproduction, Nat.sub_add_cancel hk] at ih ⊢
    linarith [ih hw]

/-- The source gate below the boundary is the nonnegative position test. -/
private theorem gate_boundary_append {d : ℕ} {A : Finset Address} {a : Address} {j : ℕ}
    (ha : a ∈ A) (hb : a ++ [j] ∉ A)
    (hclosed : ∀ u ∈ A, u.dropLast ∈ A) (c : Address → ℝ × ℝ) (v : Address)
    (hv : ∀ k ∈ v, 0 < k) :
    chaseEscapeSurvivalGate A 0 c ((a ++ [j]) ++ v) ↔
      0 ≤ position (chaseEscapeBoundaryRecoveryTime (a ++ [j]) (fun u => (c u).1) - (c (a ++ [j])).2)
        (fun w => reproduction d c ((a ++ [j]) ++ w)) v := by
  have hnot : (a ++ [j]) ++ v ∉ A := by
    intro hmem
    exact hb (mem_of_prefix_of_dropLast hclosed hmem ⟨v, rfl⟩)
  simp only [chaseEscapeSurvivalGate, hnot, false_or, zero_add]
  change chaseEscapeInfectionTime A c ((a ++ [j]) ++ v) ≤
    chaseEscapeBoundaryRecoveryTime ((a ++ [j]) ++ v) (fun u => (c u).1) ↔ _
  have h := position_add_infection_boundary (d := d) ha hb hclosed c v hv
  constructor <;> intro hg <;> linarith

/-- Prefixes before the boundary lie in the initial set. -/
private theorem take_boundary_prefix_mem {A : Finset Address} {a b : Address} {j : ℕ}
    (ha : a ∈ A) (hclosed : ∀ u ∈ A, u.dropLast ∈ A) (k : ℕ)
    (hk : k < (a ++ [j]).length) : ((a ++ [j]) ++ b).take k ∈ A := by
  have hka : k ≤ a.length := by simp at hk; omega
  rw [List.take_append_of_le_length (by
      simp only [List.length_append, List.length_singleton]
      omega), List.take_append_of_le_length hka]
  exact mem_of_prefix_of_dropLast hclosed ha (List.take_prefix k a)

/-- Survival below a boundary vertex is killed branching-walk survival. -/
private theorem survives_boundary_append {d : ℕ} {A : Finset Address} {a : Address} {j : ℕ}
    (ha : a ∈ A) (hb : a ++ [j] ∉ A)
    (hclosed : ∀ u ∈ A, u.dropLast ∈ A) (c : Address → ℝ × ℝ) (v : Address)
    (hpresent : Present (daryTree d) ((a ++ [j]) ++ v)) :
    chaseEscapeSurvives (daryTree d) A 0 c ((a ++ [j]) ++ v) ↔
      SurvivesAt (chaseEscapeBoundaryRecoveryTime (a ++ [j]) (fun u => (c u).1) - (c (a ++ [j])).2)
        (fun w => reproduction d c ((a ++ [j]) ++ w)) v := by
  have hpos : ∀ k ∈ (a ++ [j]) ++ v, 0 < k := by
    intro k hk
    have hk' := (present_daryTree d _).mp hpresent k hk
    omega
  have hsuffix (l : ℕ) :
      chaseEscapeSurvivalGate A 0 c ((a ++ [j]) ++ v.take l) ↔
        0 ≤ position (chaseEscapeBoundaryRecoveryTime (a ++ [j]) (fun u => (c u).1) - (c (a ++ [j])).2)
          (fun w => reproduction d c ((a ++ [j]) ++ w)) (v.take l) := by
    apply gate_boundary_append ha hb hclosed
    intro k hk
    exact hpos k (List.mem_append_right _ (List.take_subset l v hk))
  have hforward (hg : ∀ k ∈ Finset.range (((a ++ [j]) ++ v).length + 1),
      chaseEscapeSurvivalGate A 0 c (((a ++ [j]) ++ v).take k)) :
      SurvivesAt (chaseEscapeBoundaryRecoveryTime (a ++ [j]) (fun u => (c u).1) - (c (a ++ [j])).2)
        (fun w => reproduction d c ((a ++ [j]) ++ w)) v := by
    intro l
    apply (hsuffix l.val).mp
    have hk : (a ++ [j]).length + l.val < ((a ++ [j]) ++ v).length + 1 := by
      simp only [List.length_append]
      omega
    have hgate := hg ((a ++ [j]).length + l.val) (Finset.mem_range.mpr hk)
    rwa [List.take_length_add_append] at hgate
  have hbackward
      (hs : SurvivesAt (chaseEscapeBoundaryRecoveryTime (a ++ [j]) (fun u => (c u).1) - (c (a ++ [j])).2)
        (fun w => reproduction d c ((a ++ [j]) ++ w)) v) :
      ∀ k ∈ Finset.range (((a ++ [j]) ++ v).length + 1),
        chaseEscapeSurvivalGate A 0 c (((a ++ [j]) ++ v).take k) := by
    intro k hk
    by_cases hkb : k < (a ++ [j]).length
    · exact Or.inl (take_boundary_prefix_mem ha hclosed k hkb)
    · have hkl : k ≤ ((a ++ [j]) ++ v).length :=
        Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have heq : k = (a ++ [j]).length + (k - (a ++ [j]).length) := by omega
      rw [heq, List.take_length_add_append]
      apply (hsuffix (k - (a ++ [j]).length)).mpr
      exact hs ⟨k - (a ++ [j]).length, by
        simp only [List.length_append, List.length_singleton] at hkl hkb ⊢
        omega⟩
  rw [chaseEscapeSurvives]
  constructor
  · exact fun h => hforward h.2
  · intro h
    exact ⟨hpresent, hbackward h⟩

/-- The source survivors are the initial vertices and the disjoint surviving boundary branches. -/
private theorem surviving_eq_boundary_branches {d : ℕ} {A : Finset Address}
    (hroot : [] ∈ A) (hp : ∀ u ∈ A, Present (daryTree d) u)
    (hclosed : ∀ u ∈ A, u.dropLast ∈ A) (c : Address → ℝ × ℝ) :
    chaseEscapeClockSurviving (daryTree d) A 0 c =
      (A : Set Address) ∪ ⋃ b : ↥(criticalDaryBoundary d A),
        (fun v => b.1 ++ v) '' {v | ∃ n, v ∈ survivingGeneration
          (chaseEscapeBoundaryRecoveryTime b.1 (fun u => (c u).1) - (c b.1).2)
          (fun v => reproduction d c (b.1 ++ v)) n} := by
  ext u
  simp only [chaseEscapeClockSurviving, Set.mem_union, Finset.mem_coe, Set.mem_iUnion,
    Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · intro hu
    by_cases huA : u ∈ A
    · exact Or.inl huA
    · right
      let P := fun k => u.take k ∉ A
      have hP : ∃ k, P k := ⟨u.length, by simpa [P] using huA⟩
      let k := Nat.find hP
      have hk : u.take k ∉ A := Nat.find_spec hP
      have hk0 : k ≠ 0 := by
        intro hk0
        simp [hk0, hroot] at hk
      have hkl : k ≤ u.length := Nat.find_le (by simpa [P] using huA)
      obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have ha : u.take i ∈ A := by
        simpa [P] using Nat.find_min hP (show i < k by omega)
      have hiu : i < u.length := by omega
      have hb : u.take k = u.take i ++ [u[i]] := by
        rw [hi]
        exact List.take_succ_eq_append_getElem hiu
      have hji := (present_daryTree d u).mp hu.1 u[i] (List.getElem_mem hiu)
      have hbmem : u.take i ++ [u[i]] ∈ criticalDaryBoundary d A :=
        mem_boundary.mpr ⟨by rwa [← hb], u.take i, ha, u[i], Finset.mem_Icc.mpr hji, rfl⟩
      have hueq : (u.take i ++ [u[i]]) ++ u.drop k = u := by
        rw [← hb]
        exact List.take_append_drop k u
      have hpresent : Present (daryTree d) ((u.take i ++ [u[i]]) ++ u.drop k) :=
        by
          rw [hueq]
          exact hu.1
      have hs := (survives_boundary_append ha (by rwa [← hb]) hclosed c
        (u.drop k) hpresent).mp (by rwa [hueq])
      refine ⟨⟨_, hbmem⟩, u.drop k, ⟨(u.drop k).length, ?_⟩, hueq⟩
      apply (mem_survivingGeneration _ _ _ _).mpr
      refine ⟨(mem_generation _ _ _).mpr ⟨?_, rfl⟩, hs⟩
      rw [tree_reproduction]
      exact (present_daryTree d _).mpr fun j hj =>
        (present_daryTree d u).mp hu.1 j (List.drop_subset k u hj)
  · rintro (hu | ⟨b, v, ⟨n, hv⟩, rfl⟩)
    · exact ⟨hp u hu, fun k _ => Or.inl (mem_of_prefix_of_dropLast hclosed hu
        (List.take_prefix k u))⟩
    · obtain ⟨hbA, a, ha, j, hj, hb⟩ := mem_boundary.mp b.2
      have hv' := (mem_survivingGeneration _ _ _ _).mp hv
      have hpv := ((mem_generation _ _ _).mp hv'.1).1
      rw [tree_reproduction] at hpv
      have hpb : IsDaryAddress d b.1 := by
        have hbo : b.1 ∈ outerBoundary (daryTree d) A := by
          rw [boundary_eq d A hp hclosed]
          exact b.2
        exact (present_daryTree d _).mp hbo.1
      have hpre : Present (daryTree d) (b.1 ++ v) :=
        (present_daryTree d _).mpr fun i hi => (List.mem_append.mp hi).elim
          (hpb i) ((present_daryTree d _).mp hpv i)
      rw [← hb] at hbA hpre hv' ⊢
      exact (survives_boundary_append ha hbA hclosed c v hpre).mpr hv'.2

/-- Extended cardinality decomposes over the address lengths. -/
private theorem encard_eq_tsum_length (S : Set Address) :
    ENat.toENNReal S.encard =
      ∑' n : ℕ, ENat.toENNReal {u ∈ S | u.length = n}.encard := by
  rw [← ENNReal.tsum_set_one S, ← ENNReal.tsum_fiberwise
    (fun _ : S => (1 : ℝ≥0∞)) (fun u : S => u.1.length)]
  apply tsum_congr
  intro n
  let e : ((fun u : S => u.1.length) ⁻¹' {n} : Set S) ≃
      {u : Address // u ∈ S ∧ u.length = n} :=
    { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      left_inv := by rintro ⟨⟨u, hu⟩, hn⟩; rfl
      right_inv := by rintro ⟨u, hu, hn⟩; rfl }
  rw [← ENNReal.tsum_set_one {u : Address | u ∈ S ∧ u.length = n}]
  rw [ENNReal.tsum_set_one, ENNReal.tsum_set_one]
  exact congrArg ENat.toENNReal (Set.encard_congr e)

/-- Summing all generation counts gives the extended cardinality of the survivors. -/
private theorem encard_survivingSet (x : ℝ) (ω : ReproductionField) :
    ENat.toENNReal {v | ∃ n, v ∈ survivingGeneration x ω n}.encard =
      totalSurvivingProgeny x ω := by
  rw [encard_eq_tsum_length]
  unfold totalSurvivingProgeny
  apply tsum_congr
  intro n
  have hset : {u | (u ∈ {v | ∃ n, v ∈ survivingGeneration x ω n}) ∧
      u.length = n} = (↑(survivingGeneration x ω n) : Set Address) := by
    ext u
    simp only [Set.mem_ofPred_eq, Finset.mem_coe,
      mem_survivingGeneration, mem_generation]
    constructor
    · rintro ⟨⟨m, ⟨hp, hm⟩, hs⟩, hn⟩
      have hmn : m = n := hm.symm.trans hn
      subst m
      exact ⟨⟨hp, hn⟩, hs⟩
    · rintro ⟨⟨hp, hn⟩, hs⟩
      exact ⟨⟨n, ⟨hp, hn⟩, hs⟩, hn⟩
  rw [hset]
  simp

/-- The extended cardinal of disjoint branches adds to the initial cardinal. -/
private theorem encard_union_append_images (A B : Finset Address)
    (S : ↥B → Set Address)
    (hA : ∀ a ∈ A, ∀ (b : ↥B) (v : Address), b.1 ++ v ≠ a)
    (hB : ∀ (b b' : ↥B) (v v' : Address), b.1 ++ v = b'.1 ++ v' → b = b') :
    ENat.toENNReal ((A : Set Address) ∪ ⋃ b : ↥B, (fun v => b.1 ++ v) '' S b).encard =
      (A.card : ℝ≥0∞) + ∑ b : ↥B, ENat.toENNReal (S b).encard := by
  have hbi : Pairwise (Disjoint on fun b : ↥B => (fun v => b.1 ++ v) '' S b) := by
    intro b b' hne
    apply Set.disjoint_left.2
    rintro w ⟨v, hv, rfl⟩ ⟨v', hv', heq⟩
    exact hne (hB b b' v v' heq.symm)
  have hAB : Disjoint (A : Set Address) (⋃ b : ↥B, (fun v => b.1 ++ v) '' S b) := by
    apply Set.disjoint_left.2
    intro a ha
    simp only [Set.mem_iUnion] at *
    rintro ⟨b, v, hv, heq⟩
    exact hA a ha b v heq
  let F : ENat →+ ℝ≥0∞ :=
    { toFun := ENat.toENNReal
      map_zero' := by simp
      map_add' := ENat.toENNReal_add }
  rw [Set.encard_union_eq hAB, Set.encard_iUnion_of_finite hbi,
    finsum_eq_sum_of_fintype, ENat.toENNReal_add, Set.encard_coe_eq_coe_finsetCard]
  congr 1
  change F (∑ i, ((fun v => i.1 ++ v) '' S i).encard) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [(List.append_right_injective b.1).encard_image]
  rfl

/-- The path count is the initial cardinal plus the sum of the killed branch progenies. -/
theorem path_count (d : ℕ) (A : Finset Address) (hroot : [] ∈ A)
    (hp : ∀ u ∈ A, Present (daryTree d) u) (hconn : ∀ u ∈ A, u.dropLast ∈ A)
    (c : Address → ℝ × ℝ) :
    chaseEscapeEverInfectedCount (chaseEscapeClockPath (daryTree d) A 0 c) =
      (A.card : ℝ≥0∞) + ∑ b : ↥(criticalDaryBoundary d A),
        totalSurvivingProgeny
          (chaseEscapeBoundaryRecoveryTime b.1 (fun u => (c u).1) - (c b.1).2)
          (fun v => reproduction d c (b.1 ++ v)) := by
  rw [chaseEscapeEverInfectedCount, chaseEscapeEverInfected_eq_surviving,
    surviving_eq_boundary_branches hroot hp hconn]
  rw [encard_union_append_images A _ _ (fun _ ha => boundary_append_ne hconn ha)
    (boundary_append_inj hconn)]
  simp only [encard_survivingSet]

end PredatorPreyTrees.Theorem5
