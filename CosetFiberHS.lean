/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

-- The exact-covering interface below adapts the Formal Conjectures definition
-- with local names and a second formulation omitting the redundant nonempty field.

import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Sqrt
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Group
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum

/-!
# Coset partitions and a sufficient criterion

SatisfiesHS asks for a repeated subgroup index. The proof splits the partition
over a normal subgroup and uses the reciprocal sum of the possible indices.
The second-index criterion permits a separate estimate for the tail.
-/

open scoped Pointwise BigOperators Cardinal

namespace CosetFiberHS

/-- An exact covering of a group `G` by left cosets of finitely many subgroups,
matching `FormalConjectures/ErdosProblems/274.lean`. -/
structure ExactCovering (G : Type*) [Group G] (ι : Type*) [Fintype ι] where
  parts : ι → Subgroup G
  reps : ι → G
  disjoint : (Set.univ : Set ι).PairwiseDisjoint fun i => reps i • (parts i : Set G)
  covers : ⋃ i, reps i • (parts i : Set G) = Set.univ

/-- The canonical `Erdos274.Group.ExactCovering` record from `FormalConjectures/ErdosProblems/274.lean`
(including the automatic `nonempty` field). -/
structure ErdosExactCovering (G : Type*) [Group G] (ι : Type*) [Fintype ι] where
  parts : ι → Subgroup G
  reps : ι → G
  nonempty (i : ι) : (parts i : Set G).Nonempty
  disjoint : (Set.univ (α := ι)).PairwiseDisjoint fun i => reps i • (parts i : Set G)
  covers : ⋃ i, reps i • (parts i : Set G) = Set.univ

/-- Universe-polymorphic Herzog–Schönheim property for a group `G`. -/
def SatisfiesHS.{u, v} (G : Type u) [Group G] : Prop :=
  ∀ (ι : Type v) [Fintype ι] (P : ExactCovering G ι),
    1 < Fintype.card ι → ∃ i j : ι, i ≠ j ∧ (P.parts i).index = (P.parts j).index

/-- `SatisfiesHS` is independent of the index-type universe `v`. -/
theorem satisfiesHS_change_univ.{u, v, w} {G : Type u} [Group G]
    (h : SatisfiesHS.{u, v} G) : SatisfiesHS.{u, w} G := by
  intro ι _ P hcard
  let e : ι ≃ ULift.{v} (Fin (Fintype.card ι)) :=
    (Fintype.equivFin ι).trans Equiv.ulift.symm
  let P' : ExactCovering G (ULift.{v} (Fin (Fintype.card ι))) :=
    { parts := fun k => P.parts (e.symm k)
      reps := fun k => P.reps (e.symm k)
      disjoint := by
        intro a _ b _ hab
        exact P.disjoint (Set.mem_univ _) (Set.mem_univ _) (fun heq => hab (e.symm.injective heq))
      covers := by
        ext g
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        have hg : g ∈ ⋃ i, P.reps i • (P.parts i : Set G) := by rw [P.covers]; trivial
        rcases Set.mem_iUnion.mp hg with ⟨i, hi⟩
        exact ⟨e i, by simpa using hi⟩ }
  have hcard' : 1 < Fintype.card (ULift.{v} (Fin (Fintype.card ι))) := by
    simpa [Fintype.card_ulift, Fintype.card_fin] using hcard
  obtain ⟨a, b, hab, heq⟩ := h _ P' hcard'
  exact ⟨e.symm a, e.symm b, fun h' => hab (e.symm.injective h'), heq⟩

/-- Transfer `SatisfiesHS` along a group isomorphism `G ≃* H`. -/
theorem satisfiesHS_of_mulEquiv.{u, v, w} {G : Type u} {H : Type v} [Group G] [Group H]
    (e : G ≃* H) (hH : SatisfiesHS.{v, w} H) : SatisfiesHS.{u, w} G := by
  intro ι _ P hcard
  let P' : ExactCovering H ι :=
    { parts := fun i => (P.parts i).map e.toMonoidHom
      reps := fun i => e (P.reps i)
      disjoint := by
        intro i _ j _ hij
        rw [Function.onFun, Set.disjoint_left]
        intro y hyi hyj
        rcases hyi with ⟨x, hx, rfl⟩
        rcases hyj with ⟨z, hz, hzy⟩
        rcases hx with ⟨a, ha, rfl⟩
        rcases hz with ⟨b, hb, rfl⟩
        have h1 : P.reps i * a ∈ P.reps i • (P.parts i : Set G) := ⟨a, ha, rfl⟩
        have h2 : P.reps i * a ∈ P.reps j • (P.parts j : Set G) := by
          refine ⟨b, hb, ?_⟩
          apply e.injective
          change e (P.reps j * b) = e (P.reps i * a)
          simpa [map_mul] using hzy
        exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ i) (Set.mem_univ j) hij) h1 h2
      covers := by
        ext y
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        have hg : e.symm y ∈ ⋃ i, P.reps i • (P.parts i : Set G) := by rw [P.covers]; trivial
        rcases Set.mem_iUnion.mp hg with ⟨i, a, ha, hya⟩
        refine ⟨i, e a, ⟨a, ha, rfl⟩, ?_⟩
        change P.reps i * a = e.symm y at hya
        change e (P.reps i) * e a = y
        rw [← map_mul, hya, MulEquiv.apply_symm_apply] }
  obtain ⟨i, j, hij, heq⟩ := hH ι P' hcard
  refine ⟨i, j, hij, ?_⟩
  have hidx : ∀ k : ι, (P.parts k).index = ((P.parts k).map e.toMonoidHom).index := by
    intro k
    exact (Subgroup.index_map_equiv (P.parts k) e).symm
  rw [hidx i, hidx j]
  exact heq

/-- Trivial (cardinality `≤ 1`) finite groups vacuously satisfy `SatisfiesHS`. -/
theorem satisfiesHS_of_subsingleton.{u, v} {G : Type u} [Group G] [Subsingleton G] :
    SatisfiesHS.{u, v} G := by
  intro ι _ P hcard
  exfalso
  obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.mp hcard
  have hi : P.reps i ∈ P.reps i • (P.parts i : Set G) := ⟨1, (P.parts i).one_mem, mul_one _⟩
  have hj : P.reps i ∈ P.reps j • (P.parts j : Set G) := by
    rw [Subsingleton.elim (P.reps i) (P.reps j)]
    exact ⟨1, (P.parts j).one_mem, mul_one _⟩
  exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ i) (Set.mem_univ j) hij) hi hj

/-- Exact equivalence with `Erdos274.herzog_schonheim` from `FormalConjectures/ErdosProblems/274.lean`. -/
theorem equiv_erdos_274_herzog_schonheim.{u, v} {G : Type u} [Group G]
    (h : SatisfiesHS.{u, v} G) (_hG : 1 < ENat.card G) {ι : Type v} [Fintype ι]
    (hι : 1 < Fintype.card ι) (P : ErdosExactCovering G ι) :
    ∃ i j : ι, i ≠ j ∧ (P.parts i).index = (P.parts j).index :=
  h ι ⟨P.parts, P.reps, P.disjoint, P.covers⟩ hι

/-- Exact equivalence with `Erdos274.erdos_274` (equal subgroup cardinality) for finite groups. -/
theorem equiv_erdos_274_card.{u, v} {G : Type u} [Group G] [Fintype G]
    (h : SatisfiesHS.{u, v} G) (_hG : 1 < ENat.card G) {ι : Type v} [Fintype ι]
    (hι : 1 < Fintype.card ι) (P : ErdosExactCovering G ι) :
    ∃ i j : ι, i ≠ j ∧ #(P.parts i) = #(P.parts j) := by
  classical
  obtain ⟨i, j, hij, heq⟩ := h ι ⟨P.parts, P.reps, P.disjoint, P.covers⟩ hι
  refine ⟨i, j, hij, ?_⟩
  have hi := Subgroup.index_mul_card (P.parts i)
  have hj := Subgroup.index_mul_card (P.parts j)
  have hpos : 0 < (P.parts i).index :=
    Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := P.parts i))
  have hcard_eq : Nat.card (P.parts i) = Nat.card (P.parts j) := by
    apply Nat.eq_of_mul_eq_mul_left hpos
    rw [hi, ← hj, heq]
  have hci : #(P.parts i) = (Nat.card (P.parts i) : Cardinal.{u}) := by
    rw [Cardinal.mk_fintype, Nat.card_eq_fintype_card]
  have hcj : #(P.parts j) = (Nat.card (P.parts j) : Cardinal.{u}) := by
    rw [Cardinal.mk_fintype, Nat.card_eq_fintype_card]
  rw [hci, hcj, hcard_eq]

/-- The divisor-weighted sum `∑_{t | m, t ≤ r} t` over `ℚ`. -/
def phiSum (m r : ℕ) : ℚ :=
  ∑ t ∈ m.divisors.filter (· ≤ r), (t : ℚ)

/-- Monotonicity of `phiSum` under divisibility `m ∣ M`. -/
theorem phiSum_mono_dvd {m M r : ℕ} (hM : M ≠ 0) (hdvd : m ∣ M) :
    phiSum m r ≤ phiSum M r := by
  unfold phiSum
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro t ht
    rw [Finset.mem_filter, Nat.mem_divisors] at ht ⊢
    exact ⟨⟨dvd_trans ht.1.1 hdvd, hM⟩, ht.2⟩
  · intro t _ _
    exact Nat.cast_nonneg t

/-- Elementary bound: `phiSum m r ≤ m.divisors.card * r`. -/
theorem phiSum_le_card_divisors_mul (m r : ℕ) :
    phiSum m r ≤ (m.divisors.card : ℚ) * (r : ℚ) := by
  unfold phiSum
  calc
    ∑ t ∈ m.divisors.filter (· ≤ r), (t : ℚ)
        ≤ ∑ _t ∈ m.divisors.filter (· ≤ r), (r : ℚ) := by
          apply Finset.sum_le_sum
          intro t ht
          exact_mod_cast (Finset.mem_filter.mp ht).2
    _ = ((m.divisors.filter (· ≤ r)).card : ℚ) * (r : ℚ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (m.divisors.card : ℚ) * (r : ℚ) := by
          gcongr
          exact Finset.filter_subset _ _

/-- Universal divisor-count bound `τ(m) ≤ 2 * ⌊√m⌋`. -/
theorem card_divisors_le_two_sqrt (m : ℕ) : m.divisors.card ≤ 2 * Nat.sqrt m := by
  by_cases hm : m = 0
  · subst hm; simp
  · let A := m.divisors.filter (· ≤ Nat.sqrt m)
    let B := m.divisors.filter (fun d => Nat.sqrt m < d)
    have hsplit : m.divisors.card = A.card + B.card := by
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro d hdA hdB
        have h1 := (Finset.mem_filter.mp hdA).2
        have h2 := (Finset.mem_filter.mp hdB).2
        omega
      have hunion : A ∪ B = m.divisors := by
        ext d
        simp only [A, B, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          by_cases hd : d ≤ Nat.sqrt m
          · exact Or.inl ⟨h, hd⟩
          · exact Or.inr ⟨h, Nat.lt_of_not_ge hd⟩
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hA : A.card ≤ Nat.sqrt m := by
      have hsub : A ⊆ Finset.Icc 1 (Nat.sqrt m) := by
        intro d hd
        rw [Finset.mem_filter, Nat.mem_divisors] at hd
        rw [Finset.mem_Icc]
        exact ⟨Nat.pos_of_dvd_of_pos hd.1.1 (Nat.pos_of_ne_zero hm), hd.2⟩
      calc
        A.card ≤ (Finset.Icc 1 (Nat.sqrt m)).card := Finset.card_le_card hsub
        _ = Nat.sqrt m := by simp
    have hB : B.card ≤ Nat.sqrt m := by
      have hsub : B.image (m / ·) ⊆ Finset.Icc 1 (Nat.sqrt m) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
        rw [Finset.mem_filter, Nat.mem_divisors] at hd
        rw [Finset.mem_Icc]
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd.1.1 (Nat.pos_of_ne_zero hm)
        have hmul : (m / d) * d = m := Nat.div_mul_cancel hd.1.1
        constructor
        · exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd.1.1) hd_pos
        · by_contra hgt
          push_neg at hgt
          have h1 : Nat.sqrt m + 1 ≤ m / d := hgt
          have h2 : Nat.sqrt m + 1 ≤ d := hd.2
          have hsq : (Nat.sqrt m + 1) * (Nat.sqrt m + 1) ≤ (m / d) * d :=
            Nat.mul_le_mul h1 h2
          rw [hmul] at hsq
          have hlt := Nat.lt_succ_sqrt m
          rw [Nat.succ_eq_add_one] at hlt
          omega
      have hinj : Set.InjOn (m / ·) (B : Set ℕ) := by
        intro d₁ hd₁ d₂ hd₂ heq
        dsimp only at heq
        have h1 : d₁ ∣ m := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd₁).1).1
        have h2 : d₂ ∣ m := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd₂).1).1
        have hd₁_pos : 0 < d₁ := Nat.pos_of_dvd_of_pos h1 (Nat.pos_of_ne_zero hm)
        have hqpos : 0 < m / d₁ := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) h1) hd₁_pos
        have hmul : (m / d₁) * d₁ = (m / d₁) * d₂ := by
          rw [Nat.div_mul_cancel h1, heq, Nat.div_mul_cancel h2]
        exact Nat.eq_of_mul_eq_mul_left hqpos hmul
      calc
        B.card = (B.image (m / ·)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Icc 1 (Nat.sqrt m)).card := Finset.card_le_card hsub
        _ = Nat.sqrt m := by simp
    omega

/-- Real-valued universal bound: `(phiSum m r : ℝ) ≤ 2 * Real.sqrt m * r`. -/
theorem phiSum_le_two_sqrt_mul (m r : ℕ) :
    (phiSum m r : ℝ) ≤ 2 * Real.sqrt (m : ℝ) * (r : ℝ) := by
  have h1 : (phiSum m r : ℝ) ≤ (m.divisors.card : ℝ) * (r : ℝ) := by
    exact_mod_cast phiSum_le_card_divisors_mul m r
  have h2 : (m.divisors.card : ℝ) ≤ 2 * (Nat.sqrt m : ℝ) := by
    exact_mod_cast card_divisors_le_two_sqrt m
  have h3 : (Nat.sqrt m : ℝ) ≤ Real.sqrt (m : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
    exact_mod_cast Nat.sqrt_le m
  calc
    (phiSum m r : ℝ) ≤ (m.divisors.card : ℝ) * (r : ℝ) := h1
    _ ≤ (2 * (Nat.sqrt m : ℝ)) * (r : ℝ) := by gcongr
    _ ≤ (2 * Real.sqrt (m : ℝ)) * (r : ℝ) := by gcongr

/-- Exact cardinality factorization `|H| = |H.map mk'| * |H.subgroupOf N|` for `N ◁ G`. -/
theorem card_eq_card_map_mul_card_subgroupOf
    {G : Type*} [Group G] [Fintype G] (N : Subgroup G) [N.Normal] (H : Subgroup G) :
    Nat.card H = Nat.card (H.map (QuotientGroup.mk' N)) * Nat.card (H.subgroupOf N) := by
  classical
  let φ : H →* G ⧸ N := (QuotientGroup.mk' N).comp H.subtype
  have hcard := Subgroup.card_mul_index φ.ker
  have hrange : φ.range = H.map (QuotientGroup.mk' N) := by
    ext x
    simp [φ, Subgroup.mem_map]
  have hker_card : Nat.card φ.ker = Nat.card (H.subgroupOf N) := by
    refine Nat.card_congr ?_
    refine
      { toFun := fun x => ⟨⟨x.1.1, ?_⟩, x.1.2⟩
        invFun := fun y => ⟨⟨y.1.1, y.2⟩, ?_⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    · have hx := x.2
      rw [MonoidHom.mem_ker] at hx
      exact (QuotientGroup.eq_one_iff _).mp hx
    · rw [MonoidHom.mem_ker]
      exact (QuotientGroup.eq_one_iff _).mpr y.1.2
  have hindex_eq : φ.ker.index = Nat.card (H.map (QuotientGroup.mk' N)) := by
    rw [← hrange]
    exact (Subgroup.index_eq_card _).trans
      (Nat.card_congr (QuotientGroup.quotientKerEquivRange φ))
  rw [hker_card, hindex_eq, mul_comm] at hcard
  exact hcard.symm

/-- Index factorization `[G : H] = [G ⧸ N : H.map mk'] * [N : H.subgroupOf N]`
for a normal subgroup `N ◁ G` of a finite group `G`. -/
theorem index_mul_eq_quotient_mul_inter
    {G : Type*} [Group G] [Fintype G] (N : Subgroup G) [N.Normal] (H : Subgroup G) :
    H.index = (H.map (QuotientGroup.mk' N)).index * (H.subgroupOf N).index := by
  classical
  have h1 : (H.map (QuotientGroup.mk' N)).index * Nat.card (H.map (QuotientGroup.mk' N)) =
      Nat.card (G ⧸ N) := Subgroup.index_mul_card _
  have h2 : (H.subgroupOf N).index * Nat.card (H.subgroupOf N) = Nat.card N :=
    Subgroup.index_mul_card _
  have h3 : H.index * Nat.card H = Nat.card G := Subgroup.index_mul_card _
  have h5 := card_eq_card_map_mul_card_subgroupOf N H
  have hGcard : Nat.card (G ⧸ N) * Nat.card N = Nat.card G := by
    rw [← Subgroup.index_eq_card N, mul_comm]
    exact Subgroup.card_mul_index N
  have hHpos : 0 < Nat.card H := Nat.card_pos
  have hmul : H.index * Nat.card H =
      ((H.map (QuotientGroup.mk' N)).index * (H.subgroupOf N).index) * Nat.card H := by
    calc
      H.index * Nat.card H = Nat.card G := h3
      _ = Nat.card (G ⧸ N) * Nat.card N := hGcard.symm
      _ = ((H.map (QuotientGroup.mk' N)).index * Nat.card (H.map (QuotientGroup.mk' N))) *
          ((H.subgroupOf N).index * Nat.card (H.subgroupOf N)) := by rw [h1, h2]
      _ = ((H.map (QuotientGroup.mk' N)).index * (H.subgroupOf N).index) *
          (Nat.card (H.map (QuotientGroup.mk' N)) * Nat.card (H.subgroupOf N)) := by ring
      _ = ((H.map (QuotientGroup.mk' N)).index * (H.subgroupOf N).index) * Nat.card H := by
          rw [← h5]
  exact Nat.eq_of_mul_eq_mul_right hHpos hmul

/-- **Main Theorem (Coset-Fiber Criterion for the Herzog–Schönheim Conjecture).** -/
theorem coset_fiber_criterion.{u, v}
    {G : Type u} [Group G] [Fintype G] (N : Subgroup G) [N.Normal]
    (hQ : SatisfiesHS.{u, v} (G ⧸ N))
    (S : Finset ℕ)
    (hS_mem : ∀ K : Subgroup N, K ≠ ⊤ → K.index ∈ S)
    (hbound : ∀ r ∈ Finset.Icc 1 (Nat.card (G ⧸ N)),
      (∑ d ∈ S, (1 : ℚ) / (d : ℚ)) * phiSum (Nat.card (G ⧸ N)) r < (r : ℚ)) :
    SatisfiesHS.{u, v} G := by
  classical
  intro ι _ P hcard
  by_contra hdistinct
  push_neg at hdistinct
  let I₁ : Finset ι := Finset.univ.filter (fun i => N ≤ P.parts i)
  let I₂ : Finset ι := Finset.univ.filter (fun i => ¬ N ≤ P.parts i)
  let π : G →* G ⧸ N := QuotientGroup.mk' N
  -- Step 1: I₂ must be nonempty, else P descends to an exact covering of Q = G ⧸ N
  have hI₂_nonempty : I₂.Nonempty := by
    by_contra hI₂_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hI₂_empty
    have hall : ∀ i : ι, N ≤ P.parts i := by
      intro i
      by_contra hni
      have : i ∈ I₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hni⟩
      rw [hI₂_empty] at this
      exact Finset.notMem_empty i this
    let P' : ExactCovering (G ⧸ N) ι :=
      { parts := fun i => (P.parts i).map π
        reps := fun i => π (P.reps i)
        disjoint := by
          intro i _ j _ hij
          rw [Function.onFun, Set.disjoint_left]
          intro q hqi hqj
          rcases hqi with ⟨x, hx, rfl⟩
          rcases hqj with ⟨y, hy, hyq⟩
          rcases hx with ⟨a, ha, rfl⟩
          rcases hy with ⟨b, hb, rfl⟩
          change π (P.reps j) * π b = π (P.reps i) * π a at hyq
          have hmemN : (P.reps j * b)⁻¹ * (P.reps i * a) ∈ N := by
            rw [← QuotientGroup.eq_one_iff]
            change π ((P.reps j * b)⁻¹ * (P.reps i * a)) = 1
            rw [map_mul, map_inv, map_mul, map_mul, hyq, inv_mul_cancel]
          have hmemHj : (P.reps j * b)⁻¹ * (P.reps i * a) ∈ P.parts j := hall j hmemN
          have h1 : P.reps i * a ∈ P.reps i • (P.parts i : Set G) := ⟨a, ha, rfl⟩
          have h2 : P.reps i * a ∈ P.reps j • (P.parts j : Set G) := by
            refine ⟨b * ((P.reps j * b)⁻¹ * (P.reps i * a)), (P.parts j).mul_mem hb hmemHj, ?_⟩
            change P.reps j * (b * ((P.reps j * b)⁻¹ * (P.reps i * a))) = P.reps i * a
            group
          exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ i) (Set.mem_univ j) hij) h1 h2
        covers := by
          ext q
          simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
          rcases QuotientGroup.mk'_surjective N q with ⟨g, rfl⟩
          have hg : g ∈ ⋃ i, P.reps i • (P.parts i : Set G) := by rw [P.covers]; trivial
          rcases Set.mem_iUnion.mp hg with ⟨i, a, ha, rfl⟩
          exact ⟨i, π a, ⟨a, ha, rfl⟩, (map_mul π _ _).symm⟩ }
    obtain ⟨i, j, hij, heq⟩ := hQ ι P' hcard
    have hidx : ∀ k : ι, (P.parts k).index = ((P.parts k).map π).index := by
      intro k
      have hk := index_mul_eq_quotient_mul_inter N (P.parts k)
      have htop : (P.parts k).subgroupOf N = ⊤ := by
        ext x
        simp [Subgroup.mem_subgroupOf, hall k x.2]
      rw [htop, Subgroup.index_top, mul_one] at hk
      exact hk
    exact hdistinct i j hij (by rw [hidx i, hidx j]; exact heq)
  -- Step 2: Uncovered union U and its quotient image UQ of size r ∈ [1, m]
  let m : ℕ := Nat.card (G ⧸ N)
  let U : Finset G := I₂.biUnion (fun j => (Finset.univ.filter (· ∈ P.parts j)).image (P.reps j * ·))
  let UQ : Finset (G ⧸ N) := U.image π
  let r : ℕ := UQ.card
  have hU_mem : ∀ g : G, g ∈ U ↔ ∃ j ∈ I₂, g ∈ P.reps j • (P.parts j : Set G) := by
    intro g
    simp only [U, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, a, ha, rfl⟩
      exact ⟨j, hj, a, ha, rfl⟩
    · rintro ⟨j, hj, a, ha, hga⟩
      exact ⟨j, hj, a, ha, hga⟩
  have hU_sat : ∀ g : G, ∀ n ∈ N, g ∈ U → g * n ∈ U := by
    intro g n hn hg
    by_contra hgn
    have hcov : g * n ∈ ⋃ i, P.reps i • (P.parts i : Set G) := by rw [P.covers]; trivial
    rcases Set.mem_iUnion.mp hcov with ⟨i, hi⟩
    have hiI₁ : i ∈ I₁ := by
      by_contra hni
      have hiI₂ : i ∈ I₂ := by
        simp only [I₁, I₂, Finset.mem_filter, Finset.mem_univ, true_and] at hni ⊢
        exact hni
      exact hgn ((hU_mem _).mpr ⟨i, hiI₂, hi⟩)
    have hNi : N ≤ P.parts i := (Finset.mem_filter.mp hiI₁).2
    rcases hi with ⟨a, ha, hga⟩
    change P.reps i * a = g * n at hga
    have hg_in_i : g ∈ P.reps i • (P.parts i : Set G) := by
      refine ⟨a * n⁻¹, (P.parts i).mul_mem ha (hNi (N.inv_mem hn)), ?_⟩
      change P.reps i * (a * n⁻¹) = g
      calc
        P.reps i * (a * n⁻¹) = (P.reps i * a) * n⁻¹ := by group
        _ = (g * n) * n⁻¹ := by rw [hga]
        _ = g := by group
    rcases (hU_mem g).mp hg with ⟨j, hjI₂, hgj⟩
    have hij : i ≠ j := by
      intro heq
      subst heq
      exact (Finset.mem_filter.mp hjI₂).2 hNi
    exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ i) (Set.mem_univ j) hij) hg_in_i hgj
  have hU_card : U.card = r * Nat.card N := by
    have hfiber : ∀ q ∈ UQ, (U.filter (fun g => π g = q)).card = Nat.card N := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨g₀, hg₀, rfl⟩
      have hset : (U.filter (fun g => π g = π g₀)) =
          (Finset.univ.filter (· ∈ N)).image (g₀ * ·) := by
        ext g
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, hπ⟩
          have hmem : g₀⁻¹ * g ∈ N := by
            rw [← QuotientGroup.eq_one_iff]
            change π (g₀⁻¹ * g) = 1
            rw [map_mul, map_inv, hπ, inv_mul_cancel]
          exact ⟨g₀⁻¹ * g, hmem, by group⟩
        · rintro ⟨n, hn, rfl⟩
          refine ⟨hU_sat g₀ n hn hg₀, ?_⟩
          have h1 : π n = 1 := QuotientGroup.eq_one_iff n |>.mpr hn
          rw [map_mul, h1, mul_one]
      rw [hset, Finset.card_image_of_injective _ (mul_right_injective g₀)]
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hsum := Finset.card_eq_sum_card_fiberwise (f := π) (s := U) (t := UQ)
      (fun g hg => Finset.mem_image_of_mem π hg)
    rw [hsum, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
  have hr_mem : r ∈ Finset.Icc 1 m := by
    rw [Finset.mem_Icc]
    constructor
    · rcases hI₂_nonempty with ⟨j, hj⟩
      have hgU : P.reps j ∈ U := (hU_mem _).mpr ⟨j, hj, 1, (P.parts j).one_mem, mul_one _⟩
      exact Finset.card_pos.mpr ⟨π (P.reps j), Finset.mem_image_of_mem π hgU⟩
    · have : UQ.card ≤ Fintype.card (G ⧸ N) := Finset.card_le_univ UQ
      simpa [m, Nat.card_eq_fintype_card] using this
  -- Step 3: |U| = ∑_{j ∈ I₂} |P.parts j|
  have hU_sum : U.card = ∑ j ∈ I₂, Nat.card (P.parts j) := by
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro j _
      rw [Finset.card_image_of_injective _ (mul_right_injective (P.reps j))]
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    · intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro g hgi hgj
      rw [Finset.mem_image] at hgi hgj
      rcases hgi with ⟨a, ha, rfl⟩
      rcases hgj with ⟨b, hb, hba⟩
      have h1 : P.reps i * a ∈ P.reps i • (P.parts i : Set G) :=
        ⟨a, (Finset.mem_filter.mp ha).2, rfl⟩
      have h2 : P.reps i * a ∈ P.reps j • (P.parts j : Set G) :=
        ⟨b, (Finset.mem_filter.mp hb).2, hba⟩
      exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ i) (Set.mem_univ j) hij) h1 h2
  -- Step 4: r = ∑_{j ∈ I₂} t_j / d_j
  let tOf (j : ι) : ℕ := Nat.card ((P.parts j).map π)
  let dOf (j : ι) : ℕ := ((P.parts j).subgroupOf N).index
  have h_eq_r : (r : ℚ) = ∑ j ∈ I₂, (tOf j : ℚ) / (dOf j : ℚ) := by
    have hGcard : Nat.card G = m * Nat.card N := by
      have := Subgroup.card_mul_index N
      rw [Subgroup.index_eq_card] at this
      linarith
    have hNpos : (0 : ℚ) < (Nat.card N : ℚ) := by exact_mod_cast (Nat.card_pos (α := N))
    have h1 : (r : ℚ) * (Nat.card N : ℚ) = ∑ j ∈ I₂, (Nat.card (P.parts j) : ℚ) := by
      exact_mod_cast (hU_card.symm.trans hU_sum)
    have hterm : ∀ j ∈ I₂, (Nat.card (P.parts j) : ℚ) / (Nat.card N : ℚ) =
        (tOf j : ℚ) / (dOf j : ℚ) := by
      intro j _
      have hidx := index_mul_eq_quotient_mul_inter N (P.parts j)
      have hHj := Subgroup.index_mul_card (P.parts j)
      have hQj := Subgroup.index_mul_card ((P.parts j).map π)
      have hd_pos : (0 : ℚ) < (dOf j : ℚ) := by
        exact_mod_cast Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := (P.parts j).subgroupOf N))
      have hQidx_pos : (0 : ℚ) < (((P.parts j).map π).index : ℚ) := by
        exact_mod_cast Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := (P.parts j).map π))
      rw [div_eq_div_iff (ne_of_gt hNpos) (ne_of_gt hd_pos)]
      have hmul : (Nat.card (P.parts j) : ℚ) * (dOf j : ℚ) * (((P.parts j).map π).index : ℚ) =
          (tOf j : ℚ) * (Nat.card N : ℚ) * (((P.parts j).map π).index : ℚ) := by
        have hLHS : (Nat.card (P.parts j) : ℚ) * (dOf j : ℚ) * (((P.parts j).map π).index : ℚ) =
            (Nat.card G : ℚ) := by
          have : ((P.parts j).index : ℚ) * (Nat.card (P.parts j) : ℚ) = (Nat.card G : ℚ) := by
            exact_mod_cast hHj
          rw [hidx] at this
          push_cast at this
          linarith
        have hRHS : (tOf j : ℚ) * (Nat.card N : ℚ) * (((P.parts j).map π).index : ℚ) =
            (Nat.card G : ℚ) := by
          have hq : (((P.parts j).map π).index : ℚ) * (tOf j : ℚ) = (m : ℚ) := by
            exact_mod_cast hQj
          have hg : (Nat.card G : ℚ) = (m : ℚ) * (Nat.card N : ℚ) := by exact_mod_cast hGcard
          rw [hg]
          calc
            (tOf j : ℚ) * (Nat.card N : ℚ) * (((P.parts j).map π).index : ℚ)
                = (((P.parts j).map π).index : ℚ) * (tOf j : ℚ) * (Nat.card N : ℚ) := by ring
            _ = (m : ℚ) * (Nat.card N : ℚ) := by rw [hq]
        rw [hLHS, hRHS]
      exact mul_right_cancel₀ (ne_of_gt hQidx_pos) hmul
    calc
      (r : ℚ) = ((r : ℚ) * (Nat.card N : ℚ)) / (Nat.card N : ℚ) := by
          rw [mul_div_cancel_right₀ _ (ne_of_gt hNpos)]
      _ = (∑ j ∈ I₂, (Nat.card (P.parts j) : ℚ)) / (Nat.card N : ℚ) := by rw [h1]
      _ = ∑ j ∈ I₂, (Nat.card (P.parts j) : ℚ) / (Nat.card N : ℚ) := by
          simp_rw [div_eq_mul_inv, Finset.sum_mul]
      _ = ∑ j ∈ I₂, (tOf j : ℚ) / (dOf j : ℚ) := Finset.sum_congr rfl hterm
  -- Step 5: Membership & injectivity of j ↦ (tOf j, dOf j) on I₂
  have ht_mem : ∀ j ∈ I₂, tOf j ∈ m.divisors.filter (· ≤ r) := by
    intro j hj
    rw [Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨?_, ne_of_gt (Nat.card_pos (α := G ⧸ N))⟩, ?_⟩
    · have hQj := Subgroup.index_mul_card ((P.parts j).map π)
      exact ⟨((P.parts j).map π).index, by linarith⟩
    · have hsub : (Finset.univ.filter (· ∈ (P.parts j).map π)).image (π (P.reps j) * ·) ⊆ UQ := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨y, hy, rfl⟩
        have hy' : y ∈ (P.parts j).map π := (Finset.mem_filter.mp hy).2
        rcases hy' with ⟨a, ha, rfl⟩
        refine Finset.mem_image.mpr ⟨P.reps j * a, (hU_mem _).mpr ⟨j, hj, a, ha, rfl⟩, ?_⟩
        exact map_mul π (P.reps j) a
      have hcard_le := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (mul_right_injective (π (P.reps j)))] at hcard_le
      simpa [tOf, r, Nat.card_eq_fintype_card, Fintype.card_subtype] using hcard_le
  have hd_mem : ∀ j ∈ I₂, dOf j ∈ S := by
    intro j hj
    apply hS_mem
    intro htop
    have hNj : N ≤ P.parts j := by
      intro x hx
      have : (⟨x, hx⟩ : N) ∈ (P.parts j).subgroupOf N := by rw [htop]; trivial
      exact this
    exact (Finset.mem_filter.mp hj).2 hNj
  have hinj : Set.InjOn (fun j => (tOf j, dOf j)) (I₂ : Set ι) := by
    intro j₁ _ j₂ _ heq
    have ht_eq : tOf j₁ = tOf j₂ := congrArg Prod.fst heq
    have hd_eq : dOf j₁ = dOf j₂ := congrArg Prod.snd heq
    by_contra hne
    have hq1 := Subgroup.index_mul_card ((P.parts j₁).map π)
    have hq2 := Subgroup.index_mul_card ((P.parts j₂).map π)
    have hq_eq : ((P.parts j₁).map π).index = ((P.parts j₂).map π).index := by
      have htpos : 0 < tOf j₁ := Nat.card_pos
      have : ((P.parts j₁).map π).index * tOf j₁ = ((P.parts j₂).map π).index * tOf j₁ := by
        calc
          ((P.parts j₁).map π).index * tOf j₁ = Nat.card (G ⧸ N) := hq1
          _ = ((P.parts j₂).map π).index * tOf j₂ := hq2.symm
          _ = ((P.parts j₂).map π).index * tOf j₁ := by rw [ht_eq]
      exact Nat.eq_of_mul_eq_mul_right htpos this
    have hn_eq : (P.parts j₁).index = (P.parts j₂).index := by
      rw [index_mul_eq_quotient_mul_inter N (P.parts j₁),
          index_mul_eq_quotient_mul_inter N (P.parts j₂)]
      dsimp only [dOf] at hd_eq
      rw [hq_eq, hd_eq]
    exact hdistinct j₁ j₂ hne hn_eq
  -- Step 6: Sum over (m.divisors.filter (· ≤ r)) ×ˢ S to reach contradiction
  have hle : (r : ℚ) ≤ (∑ d ∈ S, (1 : ℚ) / (d : ℚ)) * phiSum m r := by
    rw [h_eq_r]
    have hrew : ∑ j ∈ I₂, (tOf j : ℚ) / (dOf j : ℚ) =
        ∑ p ∈ I₂.image (fun j => (tOf j, dOf j)), (p.1 : ℚ) / (p.2 : ℚ) := by
      rw [Finset.sum_image (f := fun p : ℕ × ℕ => (p.1 : ℚ) / (p.2 : ℚ)) hinj]
    rw [hrew]
    have hsub : I₂.image (fun j => (tOf j, dOf j)) ⊆ (m.divisors.filter (· ≤ r)) ×ˢ S := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
      exact Finset.mem_product.mpr ⟨ht_mem j hj, hd_mem j hj⟩
    calc
      ∑ p ∈ I₂.image (fun j => (tOf j, dOf j)), (p.1 : ℚ) / (p.2 : ℚ)
          ≤ ∑ p ∈ (m.divisors.filter (· ≤ r)) ×ˢ S, (p.1 : ℚ) / (p.2 : ℚ) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hsub
            intro p _ _
            exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ = ∑ t ∈ m.divisors.filter (· ≤ r), ∑ d ∈ S, (t : ℚ) / (d : ℚ) :=
            Finset.sum_product ..
      _ = ∑ t ∈ m.divisors.filter (· ≤ r), (t : ℚ) * ∑ d ∈ S, (1 : ℚ) / (d : ℚ) := by
            apply Finset.sum_congr rfl
            intro t _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro d _
            ring
      _ = (∑ d ∈ S, (1 : ℚ) / (d : ℚ)) * phiSum m r := by
            rw [← Finset.sum_mul, mul_comm]
            rfl
  exact not_lt_of_ge hle (hbound r hr_mem)

/-- **Second-Index Jump Criterion:** If every proper subgroup of `N ◁ G` either has index in `S₁`
or has index `≥ P₂`, and `(∑_{d ∈ S₁} 1/d + R) * phiSum M r < r` where `|G/N| ∣ M` and
`∑_{d ∣ |N|, d ≥ P₂} 1/d ≤ R`, then `G` satisfies the Herzog–Schönheim Conjecture. -/
theorem second_index_jump_criterion.{u, v}
    {G : Type u} [Group G] [Fintype G] (N : Subgroup G) [N.Normal]
    (hQ : SatisfiesHS.{u, v} (G ⧸ N))
    (M : ℕ) (hM : M ≠ 0) (hdvd : Nat.card (G ⧸ N) ∣ M)
    (S₁ : Finset ℕ) (P₂ : ℕ) (R : ℝ)
    (hjump : ∀ K : Subgroup N, K ≠ ⊤ → K.index ∈ S₁ ∨ P₂ ≤ K.index)
    (htail : (∑ d ∈ (Nat.card N).divisors.filter (P₂ ≤ ·), (1 : ℝ) / (d : ℝ)) ≤ R)
    (hbound : ∀ r ∈ Finset.Icc 1 M,
      ((∑ d ∈ S₁, (1 : ℝ) / (d : ℝ)) + R) * (phiSum M r : ℝ) < (r : ℝ)) :
    SatisfiesHS.{u, v} G := by
  classical
  let S : Finset ℕ := S₁ ∪ (Nat.card N).divisors.filter (P₂ ≤ ·)
  have hS_mem : ∀ K : Subgroup N, K ≠ ⊤ → K.index ∈ S := by
    intro K hK
    rcases hjump K hK with h1 | h2
    · exact Finset.mem_union_left _ h1
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, ?_⟩, h2⟩)
      · exact ⟨Nat.card K, (Subgroup.index_mul_card K).symm⟩
      · exact ne_of_gt (Nat.card_pos (α := N))
  have hbound' : ∀ r ∈ Finset.Icc 1 (Nat.card (G ⧸ N)),
      (∑ d ∈ S, (1 : ℚ) / (d : ℚ)) * phiSum (Nat.card (G ⧸ N)) r < (r : ℚ) := by
    intro r hr
    have hrM : r ∈ Finset.Icc 1 M := by
      rw [Finset.mem_Icc] at hr ⊢
      exact ⟨hr.1, le_trans hr.2 (Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hdvd)⟩
    have hsum_real : (∑ d ∈ S, (1 : ℝ) / (d : ℝ)) ≤ (∑ d ∈ S₁, (1 : ℝ) / (d : ℝ)) + R := by
      have hu : (∑ d ∈ S, (1 : ℝ) / (d : ℝ)) +
          (∑ d ∈ S₁ ∩ (Nat.card N).divisors.filter (P₂ ≤ ·), (1 : ℝ) / (d : ℝ)) =
          (∑ d ∈ S₁, (1 : ℝ) / (d : ℝ)) +
          (∑ d ∈ (Nat.card N).divisors.filter (P₂ ≤ ·), (1 : ℝ) / (d : ℝ)) :=
        Finset.sum_union_inter
      have hinter_nonneg : (0 : ℝ) ≤
          ∑ d ∈ S₁ ∩ (Nat.card N).divisors.filter (P₂ ≤ ·), (1 : ℝ) / (d : ℝ) :=
        Finset.sum_nonneg (fun _ _ => by positivity)
      linarith
    have hphi_nonneg : (0 : ℝ) ≤ (phiSum (Nat.card (G ⧸ N)) r : ℝ) := by
      have hq : (0 : ℚ) ≤ phiSum (Nat.card (G ⧸ N)) r :=
        Finset.sum_nonneg (fun t _ => Nat.cast_nonneg t)
      exact_mod_cast hq
    have hphi_mono : (phiSum (Nat.card (G ⧸ N)) r : ℝ) ≤ (phiSum M r : ℝ) := by
      exact_mod_cast phiSum_mono_dvd hM hdvd
    have hS_nonneg : (0 : ℝ) ≤ (∑ d ∈ S₁, (1 : ℝ) / (d : ℝ)) + R := by
      have h1 : (0 : ℝ) ≤ ∑ d ∈ S₁, (1 : ℝ) / (d : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
      have h2 : (0 : ℝ) ≤ ∑ d ∈ (Nat.card N).divisors.filter (P₂ ≤ ·), (1 : ℝ) / (d : ℝ) :=
        Finset.sum_nonneg (fun _ _ => by positivity)
      linarith
    have hlt_real : (((∑ d ∈ S, (1 : ℚ) / (d : ℚ)) * phiSum (Nat.card (G ⧸ N)) r : ℚ) : ℝ) < (r : ℝ) := by
      have hcast_sum : ((∑ d ∈ S, (1 : ℚ) / (d : ℚ) : ℚ) : ℝ) = ∑ d ∈ S, (1 : ℝ) / (d : ℝ) := by
        change (Rat.castHom ℝ) (∑ d ∈ S, (1 : ℚ) / (d : ℚ)) = _
        rw [map_sum]
        simp
      rw [Rat.cast_mul, hcast_sum]
      calc
        (∑ d ∈ S, (1 : ℝ) / (d : ℝ)) * (phiSum (Nat.card (G ⧸ N)) r : ℝ)
            ≤ ((∑ d ∈ S₁, (1 : ℝ) / (d : ℝ)) + R) * (phiSum (Nat.card (G ⧸ N)) r : ℝ) :=
              mul_le_mul_of_nonneg_right hsum_real hphi_nonneg
        _ ≤ ((∑ d ∈ S₁, (1 : ℝ) / (d : ℝ)) + R) * (phiSum M r : ℝ) :=
              mul_le_mul_of_nonneg_left hphi_mono hS_nonneg
        _ < (r : ℝ) := hbound r hrM
    exact_mod_cast hlt_real
  exact coset_fiber_criterion N hQ S hS_mem hbound'

-- ==============================================================================
-- INTEGER-ARITHMETIC CERTIFICATE LIFTING & FAST DIVISOR-LIST BUILDERS
-- ==============================================================================

/-- Pure `ℕ` lifting lemma: if every `d ∈ S` divides `N > 0` and
`(∑ d ∈ S, N / d) * (∑ t ∈ M.divisors.filter (· ≤ r), t) < N * r`,
then `(∑ d ∈ S, (1 : ℚ) / d) * phiSum M r < r`. -/
theorem nat_cert_to_rat {N M r : ℕ} {S : Finset ℕ} (hN : 0 < N)
    (hdvd : ∀ d ∈ S, d ∣ N)
    (hnat : (∑ d ∈ S, N / d) * (∑ t ∈ M.divisors.filter (· ≤ r), t) < N * r) :
    (∑ d ∈ S, (1 : ℚ) / (d : ℚ)) * phiSum M r < (r : ℚ) := by
  have hNpos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hN
  have hsum : (N : ℚ) * ∑ d ∈ S, (1 : ℚ) / (d : ℚ) = ((∑ d ∈ S, N / d : ℕ) : ℚ) := by
    rw [Finset.mul_sum, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro d hd
    have hdk : d ∣ N := hdvd d hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdk hN
    have hd_ne : (d : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hd_pos
    have hmul : (N / d : ℕ) * d = N := Nat.div_mul_cancel hdk
    have hmulq : ((N / d : ℕ) : ℚ) * (d : ℚ) = (N : ℚ) := by exact_mod_cast hmul
    rw [mul_one_div, div_eq_iff hd_ne]
    exact hmulq.symm
  have hphi : phiSum M r = ((∑ t ∈ M.divisors.filter (· ≤ r), t : ℕ) : ℚ) := by
    unfold phiSum
    rw [Nat.cast_sum]
  have hq : ((∑ d ∈ S, N / d : ℕ) : ℚ) * ((∑ t ∈ M.divisors.filter (· ≤ r), t : ℕ) : ℚ) <
      (N : ℚ) * (r : ℚ) := by exact_mod_cast hnat
  have hmul_lt : (N : ℚ) * ((∑ d ∈ S, (1 : ℚ) / (d : ℚ)) * phiSum M r) < (N : ℚ) * (r : ℚ) := by
    rw [← mul_assoc, hsum, hphi]
    exact hq
  exact lt_of_mul_lt_mul_left hmul_lt (le_of_lt hNpos)

/-- Fast `List`-based divisor generator for products of prime powers. -/
def mulList (A B : List ℕ) : List ℕ :=
  A.flatMap (fun a => B.map (fun b => a * b))

theorem mem_mulList_of_dvd {a b d : ℕ} {A B : List ℕ}
    (ha : ∀ x, x ∣ a → x ∈ A) (hb : ∀ y, y ∣ b → y ∈ B) (hd : d ∣ a * b) :
    d ∈ mulList A B := by
  obtain ⟨x, y, hx, hy, rfl⟩ := Nat.dvd_mul.mp hd
  unfold mulList
  rw [List.mem_flatMap]
  exact ⟨x, ha x hx, List.mem_map.mpr ⟨y, hb y hy, rfl⟩⟩

def primePowList (p e : ℕ) : List ℕ :=
  (List.range (e + 1)).map (p ^ ·)

theorem mem_primePowList {p e d : ℕ} (hp : p.Prime) (hd : d ∣ p ^ e) :
    d ∈ primePowList p e := by
  rw [Nat.dvd_prime_pow hp] at hd
  rcases hd with ⟨k, hk, rfl⟩
  unfold primePowList
  exact List.mem_map.mpr ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩

/-- Lifting a `List ℕ` upper bound directly to the `Finset ℕ` rational bound. -/
theorem list_cert_to_rat {N M r : ℕ} {L : List ℕ} (hN : 0 < N)
    (hdvd : ∀ d ∈ L, d ∣ N)
    (hnat : (L.map (N / ·)).sum * (∑ t ∈ M.divisors.filter (· ≤ r), t) < N * r) :
    (∑ d ∈ L.toFinset, (1 : ℚ) / (d : ℚ)) * phiSum M r < (r : ℚ) := by
  refine nat_cert_to_rat (N := N) hN (fun d hd => hdvd d (List.mem_toFinset.mp hd)) ?_
  have hle : (∑ d ∈ L.toFinset, N / d) ≤ (L.map (N / ·)).sum := by
    have hsub : L.toFinset.val ≤ (L : Multiset ℕ) := by
      simpa using (List.dedup_sublist L).subperm
    have hmap : L.toFinset.val.map (N / ·) ≤ (L : Multiset ℕ).map (N / ·) :=
      Multiset.map_le_map hsub
    rcases Multiset.le_iff_exists_add.mp hmap with ⟨rest, hrest⟩
    have hLsum : ((L : Multiset ℕ).map (N / ·)).sum = (L.map (N / ·)).sum := by
      simp
    rw [Finset.sum_eq_multiset_sum, ← hLsum, hrest, Multiset.sum_add]
    exact Nat.le_add_right _ _
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hle) hnat

/-- Variant of `coset_fiber_criterion` using a divisor-multiple `M` (`|G/N| ∣ M`) via `phiSum_mono_dvd`. -/
theorem coset_fiber_criterion_of_dvd.{u, v}
    {G : Type u} [Group G] [Fintype G] (N : Subgroup G) [N.Normal]
    (hQ : SatisfiesHS.{u, v} (G ⧸ N))
    (M : ℕ) (hM : M ≠ 0) (hdvd : Nat.card (G ⧸ N) ∣ M)
    (S : Finset ℕ)
    (hS_mem : ∀ K : Subgroup N, K ≠ ⊤ → K.index ∈ S)
    (hbound : ∀ r ∈ Finset.Icc 1 M,
      (∑ d ∈ S, (1 : ℚ) / (d : ℚ)) * phiSum M r < (r : ℚ)) :
    SatisfiesHS.{u, v} G := by
  refine coset_fiber_criterion N hQ S hS_mem ?_
  intro r hr
  have hrM : r ∈ Finset.Icc 1 M := by
    rw [Finset.mem_Icc] at hr ⊢
    exact ⟨hr.1, le_trans hr.2 (Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hdvd)⟩
  have hS_nonneg : (0 : ℚ) ≤ ∑ d ∈ S, (1 : ℚ) / (d : ℚ) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  calc
    (∑ d ∈ S, (1 : ℚ) / (d : ℚ)) * phiSum (Nat.card (G ⧸ N)) r
        ≤ (∑ d ∈ S, (1 : ℚ) / (d : ℚ)) * phiSum M r :=
          mul_le_mul_of_nonneg_left (phiSum_mono_dvd hM hdvd) hS_nonneg
    _ < (r : ℚ) := hbound r hrM

end CosetFiberHS
