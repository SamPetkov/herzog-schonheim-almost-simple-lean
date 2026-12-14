import CosetFiberHS
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Finite supersolvable groups

Theorem Q1 follows by normal p-group descent and a Sylow tower. This supplies
the supersolvable case of the quotient argument. See Berger, Felzenbaum and
Fraenkel (1987) for the corresponding mathematical result.
-/

open scoped Pointwise BigOperators

namespace QuotientHS

open CosetFiberHS

-- ==============================================================================
-- SECTION 1: EULER PRODUCT BOUND & ELEMENTARY PRIME-POWER HELPERS
-- ==============================================================================

/-- Euler factor product `∏_{p | n} p / (p - 1)` over `ℚ`. -/
def eulerProd (n : ℕ) : ℚ :=
  ∏ p ∈ n.primeFactors, (p : ℚ) / ((p : ℚ) - 1)

theorem eulerProd_one : eulerProd 1 = 1 := by
  simp [eulerProd]

theorem eulerProd_pos (n : ℕ) : 0 < eulerProd n := by
  unfold eulerProd
  apply Finset.prod_pos
  intro p hp
  have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  have h1 : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (by omega : 0 < p)
  have h2 : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (by omega : 1 < p)
    linarith
  exact div_pos h1 h2

theorem eulerProd_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : a.Coprime b) :
    eulerProd (a * b) = eulerProd a * eulerProd b := by
  unfold eulerProd
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union hcop.disjoint_primeFactors]

theorem eulerProd_prime_pow {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    eulerProd (p ^ e) = (p : ℚ) / ((p : ℚ) - 1) := by
  unfold eulerProd
  rw [Nat.primeFactors_pow p (ne_of_gt he), hp.primeFactors, Finset.prod_singleton]

/-- Elementary induction: `∏_{q < n, q prime} q / (q - 1) ≤ n - 1` for every `n ≥ 2`. -/
theorem prod_primes_lt_le_pred :
    ∀ n : ℕ, 2 ≤ n →
      (∏ q ∈ (Finset.range n).filter Nat.Prime, (q : ℚ) / ((q : ℚ) - 1)) ≤ (n : ℚ) - 1 := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 2
    · have hk1 : k = 1 := by omega
      subst hk1
      have hemp : (Finset.range 2).filter Nat.Prime = ∅ := by decide
      rw [hemp]
      norm_num
    · have hk2 : 2 ≤ k := by omega
      have hih := ih hk2
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases hkp : k.Prime
      · rw [if_pos hkp, Finset.prod_insert]
        · have hk1 : (0 : ℚ) < (k : ℚ) - 1 := by
            have : (1 : ℚ) < (k : ℚ) := by exact_mod_cast hkp.one_lt
            linarith
          have hmul : (k : ℚ) / ((k : ℚ) - 1) * ((k : ℚ) - 1) = (k : ℚ) :=
            div_mul_cancel₀ _ (ne_of_gt hk1)
          have hpos : (0 : ℚ) ≤ (k : ℚ) / ((k : ℚ) - 1) := by positivity
          calc
            (k : ℚ) / ((k : ℚ) - 1) *
                ∏ q ∈ (Finset.range k).filter Nat.Prime, (q : ℚ) / ((q : ℚ) - 1)
                ≤ (k : ℚ) / ((k : ℚ) - 1) * ((k : ℚ) - 1) :=
                  mul_le_mul_of_nonneg_left hih hpos
            _ = (k : ℚ) := hmul
            _ = ((k + 1 : ℕ) : ℚ) - 1 := by push_cast; ring
        · simp
      · rw [if_neg hkp]
        calc
          ∏ q ∈ (Finset.range k).filter Nat.Prime, (q : ℚ) / ((q : ℚ) - 1)
              ≤ (k : ℚ) - 1 := hih
          _ ≤ ((k + 1 : ℕ) : ℚ) - 1 := by push_cast; linarith

/-- If every prime factor of `m` is `< p` (`p ≥ 2`), then `eulerProd m < p`. -/
theorem eulerProd_lt_of_primeFactors_lt {m p : ℕ} (hp : 2 ≤ p)
    (hlt : ∀ q ∈ m.primeFactors, q < p) : eulerProd m < (p : ℚ) := by
  let B : Finset ℕ := (Finset.range p).filter Nat.Prime
  have hsub : m.primeFactors ⊆ B := by
    intro q hq
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hlt q hq, Nat.prime_of_mem_primeFactors hq⟩
  have hge1 : ∀ q ∈ B \ m.primeFactors, (1 : ℚ) ≤ (q : ℚ) / ((q : ℚ) - 1) := by
    intro q hq
    have hqp : q.Prime := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1).2
    have hq1 : (0 : ℚ) < (q : ℚ) - 1 := by
      have : (1 : ℚ) < (q : ℚ) := by exact_mod_cast hqp.one_lt
      linarith
    rw [one_le_div hq1]
    linarith
  have hprod_ge1 : (1 : ℚ) ≤ ∏ q ∈ B \ m.primeFactors, (q : ℚ) / ((q : ℚ) - 1) := by
    have haux : ∀ s : Finset ℕ, (∀ q ∈ s, (1 : ℚ) ≤ (q : ℚ) / ((q : ℚ) - 1)) →
        (1 : ℚ) ≤ ∏ q ∈ s, (q : ℚ) / ((q : ℚ) - 1) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hs
        rw [Finset.prod_insert ha]
        have h1 : (1 : ℚ) ≤ (a : ℚ) / ((a : ℚ) - 1) := hs a (Finset.mem_insert_self a s)
        have h2 : (1 : ℚ) ≤ ∏ q ∈ s, (q : ℚ) / ((q : ℚ) - 1) :=
          ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))
        nlinarith
    exact haux (B \ m.primeFactors) hge1
  have hle : eulerProd m ≤ ∏ q ∈ B, (q : ℚ) / ((q : ℚ) - 1) := by
    unfold eulerProd
    rw [← Finset.prod_sdiff hsub]
    calc
      ∏ q ∈ m.primeFactors, (q : ℚ) / ((q : ℚ) - 1)
          = 1 * ∏ q ∈ m.primeFactors, (q : ℚ) / ((q : ℚ) - 1) := (one_mul _).symm
      _ ≤ (∏ q ∈ B \ m.primeFactors, (q : ℚ) / ((q : ℚ) - 1)) *
            ∏ q ∈ m.primeFactors, (q : ℚ) / ((q : ℚ) - 1) :=
            mul_le_mul_of_nonneg_right hprod_ge1 (le_of_lt (eulerProd_pos m))
  have hbound := prod_primes_lt_le_pred p hp
  linarith

/-- Geometric sum bound in `ℚ`: for `q ≥ 2` and `s ⊆ range (k + 1)`,
`(∑ i ∈ s, q^i) < (q / (q - 1)) * q^k`. -/
theorem sum_prime_pow_lt {q k : ℕ} (hq : 2 ≤ q) {s : Finset ℕ} (hs : ∀ i ∈ s, i ≤ k) :
    (∑ i ∈ s, ((q ^ i : ℕ) : ℚ)) < ((q : ℚ) / ((q : ℚ) - 1)) * ((q ^ k : ℕ) : ℚ) := by
  have hq1 : (0 : ℚ) < (q : ℚ) - 1 := by
    have : (1 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 1 < q)
    linarith
  have hsub : s ⊆ Finset.range (k + 1) := by
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hs i hi))
  have hle : (∑ i ∈ s, ((q ^ i : ℕ) : ℚ)) ≤ ∑ i ∈ Finset.range (k + 1), ((q : ℚ) ^ i) := by
    have hcast : ∀ i ∈ s, ((q ^ i : ℕ) : ℚ) = (q : ℚ) ^ i := fun i _ => by push_cast; rfl
    rw [Finset.sum_congr rfl hcast]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
  have hgeom : (∑ i ∈ Finset.range (k + 1), (q : ℚ) ^ i) * ((q : ℚ) - 1) = (q : ℚ) ^ (k + 1) - 1 := by
    simpa [mul_comm] using geom_sum_mul (q : ℚ) (k + 1)
  have hlt_mul : (∑ i ∈ s, ((q ^ i : ℕ) : ℚ)) * ((q : ℚ) - 1) < (q : ℚ) * ((q ^ k : ℕ) : ℚ) := by
    calc
      (∑ i ∈ s, ((q ^ i : ℕ) : ℚ)) * ((q : ℚ) - 1)
          ≤ (∑ i ∈ Finset.range (k + 1), (q : ℚ) ^ i) * ((q : ℚ) - 1) :=
            mul_le_mul_of_nonneg_right hle (le_of_lt hq1)
      _ = (q : ℚ) ^ (k + 1) - 1 := hgeom
      _ < (q : ℚ) ^ (k + 1) := by linarith
      _ = (q : ℚ) * ((q ^ k : ℕ) : ℚ) := by push_cast; rw [pow_succ']
  rw [div_mul_eq_mul_div, lt_div_iff₀ hq1]
  exact hlt_mul

-- Small group-theory helpers
private theorem normal_map_of_surjective {G H : Type*} [Group G] [Group H]
    (N : Subgroup G) [hN : N.Normal] {f : G →* H} (hf : Function.Surjective f) :
    (N.map f).Normal := by
  constructor
  rintro _ ⟨x, hx, rfl⟩ y
  obtain ⟨g, rfl⟩ := hf y
  exact ⟨g * x * g⁻¹, hN.conj_mem x hx g, by simp⟩

private theorem orderOf_dvd_card_of_mem {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} {x : G} (hx : x ∈ H) : orderOf x ∣ Nat.card H := by
  haveI : Fintype H := Fintype.ofFinite H
  have hord : orderOf (⟨x, hx⟩ : H) = orderOf x := (Subgroup.orderOf_coe ⟨x, hx⟩).symm
  rw [← hord]
  exact orderOf_dvd_natCard (⟨x, hx⟩ : H)

private theorem normal_subgroupOf {G : Type*} [Group G] (N H : Subgroup G) [hN : N.Normal] :
    (N.subgroupOf H).Normal :=
  ⟨fun x hx y => hN.conj_mem x.1 hx y.1⟩

private theorem card_coset_union_eq_finset {Q : Type*} [Group Q] [Fintype Q]
    [DecidableEq Q] {J : Type*} (s : Finset J) (a : J → Q) (L : J → Subgroup Q)
    [∀ j, DecidablePred (· ∈ L j)] :
    Set.ncard (⋃ j ∈ s, a j • (L j : Set Q)) =
      (s.biUnion (fun j => (Finset.univ.filter (· ∈ L j)).image (a j * ·))).card := by
  have hset : (⋃ j ∈ s, a j • (L j : Set Q)) =
      ((s.biUnion (fun j => (Finset.univ.filter (· ∈ L j)).image (a j * ·)) : Finset Q) : Set Q) := by
    ext g
    simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, h, hh, rfl⟩; exact ⟨j, hj, h, hh, rfl⟩
    · rintro ⟨j, hj, h, hh, rfl⟩; exact ⟨j, hj, h, hh, rfl⟩
  rw [hset, Set.ncard_coe_finset]

-- ==============================================================================
-- SECTION 2: HALL PRIME-POWER TOWERS & THE 10-LINE COSET-UNION BOUND
-- ==============================================================================

/-- A finite group `Q` has a Hall prime-power tower (for some ordering of its prime divisors)
if either `|Q| = 1`, or `Q` has a normal Hall `q'`-subgroup `M ◁ Q` with `|Q ⧸ M| = q^e`
(`q` prime, `e > 0`, `q ∤ |M|`) such that `M` also has a Hall prime-power tower. -/
inductive HasHallTower.{u} : ∀ (Q : Type u) [Group Q] [Finite Q], Prop
  | one (Q : Type u) [Group Q] [Finite Q] (h : Nat.card Q = 1) : HasHallTower Q
  | step (Q : Type u) [Group Q] [Finite Q] (M : Subgroup Q) [M.Normal]
      (q e : ℕ) (hq : q.Prime) (he : 0 < e)
      (hQ : Nat.card (Q ⧸ M) = q ^ e) (hM : ¬ q ∣ Nat.card M)
      (ih : HasHallTower M) : HasHallTower Q

/-- Transfer `HasHallTower` along a group isomorphism `Q₁ ≃* Q₂`. -/
theorem hasHallTower_of_mulEquiv.{u, v} {Q₁ : Type u} {Q₂ : Type v}
    [Group Q₁] [Finite Q₁] [Group Q₂] [Finite Q₂]
    (e : Q₁ ≃* Q₂) (ht : HasHallTower Q₂) : HasHallTower Q₁ := by
  classical
  induction ht generalizing Q₁ with
  | one Q₂ h1 =>
    refine HasHallTower.one Q₁ ?_
    rw [Nat.card_congr e.toEquiv, h1]
  | step Q₂ M q k hq hk hQ hM _ ih =>
    let M₁ : Subgroup Q₁ := M.comap e.toMonoidHom
    haveI : M₁.Normal := Subgroup.Normal.comap ‹M.Normal› e.toMonoidHom
    let eM : M₁ ≃* M :=
      { toFun := fun x => ⟨e x.1, x.2⟩
        invFun := fun y => ⟨e.symm y.1, by simp [M₁, y.2]⟩
        left_inv := fun x => by ext; simp
        right_inv := fun y => by ext; simp
        map_mul' := fun x y => by ext; simp }
    have hcardM₁ : Nat.card M₁ = Nat.card M := Nat.card_congr eM.toEquiv
    have hcardQ₁ : Nat.card (Q₁ ⧸ M₁) = Nat.card (Q₂ ⧸ M) := by
      have h1 : Nat.card (Q₁ ⧸ M₁) * Nat.card M₁ = Nat.card Q₁ := by
        rw [← Subgroup.index_eq_card, mul_comm]; exact Subgroup.card_mul_index M₁
      have h2 : Nat.card (Q₂ ⧸ M) * Nat.card M = Nat.card Q₂ := by
        rw [← Subgroup.index_eq_card, mul_comm]; exact Subgroup.card_mul_index M
      have hG : Nat.card Q₁ = Nat.card Q₂ := Nat.card_congr e.toEquiv
      have hMpos : 0 < Nat.card M := Nat.card_pos
      apply Nat.eq_of_mul_eq_mul_right hMpos
      rw [← hcardM₁, h1, hG, hcardM₁, h2]
    refine HasHallTower.step Q₁ M₁ q k hq hk (hcardQ₁.trans hQ) (by rwa [hcardM₁]) ?_
    exact ih eM

/-- Internal `ℕ`-indexed version of `coset_union_bound_of_hasHallTower` (avoids universe mismatch on `ih`). -/
private theorem coset_union_bound_of_hasHallTower_nat.{u}
    {Q : Type u} [Group Q] [Finite Q] (ht : HasHallTower Q) :
    ∀ (s : Finset ℕ) (a : ℕ → Q) (L : ℕ → Subgroup Q),
      Set.InjOn (fun j => Nat.card (L j)) (s : Set ℕ) →
      (∑ j ∈ s, (Nat.card (L j) : ℚ)) ≤
        eulerProd (Nat.card Q) * (Set.ncard (⋃ j ∈ s, a j • (L j : Set Q)) : ℚ) := by
  classical
  induction ht with
  | one Q h1 =>
    haveI : Fintype Q := Fintype.ofFinite Q
    intro s a L hinj
    rw [h1, eulerProd_one, one_mul, card_coset_union_eq_finset]
    by_cases hs : s = ∅
    · subst hs; simp
    · obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.mpr hs
      have hcard_one : ∀ j ∈ s, Nat.card (L j) = 1 := by
        intro j _
        have hpos : 0 < Nat.card (L j) := Nat.card_pos
        have hle : Nat.card (L j) ≤ Nat.card Q :=
          Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card (L j))
        omega
      have hs_sub : s = {j₀} := by
        ext j
        simp only [Finset.mem_singleton]
        constructor
        · intro hj
          exact hinj hj hj₀ ((hcard_one j hj).trans (hcard_one j₀ hj₀).symm)
        · rintro rfl; exact hj₀
      rw [hs_sub, Finset.sum_singleton, hcard_one j₀ hj₀]
      have hW_pos : 1 ≤ ((({j₀} : Finset ℕ).biUnion
          (fun j => (Finset.univ.filter (· ∈ L j)).image (a j * ·))).card) := by
        refine Finset.card_pos.mpr ⟨a j₀, ?_⟩
        rw [Finset.mem_biUnion]
        refine ⟨j₀, Finset.mem_singleton_self j₀, Finset.mem_image.mpr ⟨1, ?_, mul_one _⟩⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ 1, (L j₀).one_mem⟩
      exact_mod_cast hW_pos
  | step Q M q e hq he hQ hM _ ih =>
    haveI : Fintype Q := Fintype.ofFinite Q
    haveI : Fintype M := Fintype.ofFinite M
    haveI : Fintype (Q ⧸ M) := Fintype.ofFinite (Q ⧸ M)
    intro s a L hinj
    rw [card_coset_union_eq_finset]
    let π : Q →* Q ⧸ M := QuotientGroup.mk' M
    let W : Finset Q := s.biUnion (fun j => (Finset.univ.filter (· ∈ L j)).image (a j * ·))
    let dOf (j : ℕ) : ℕ := Nat.card ((L j).subgroupOf M)
    let tOf (j : ℕ) : ℕ := Nat.card ((L j).map π)
    have hcard_fac : ∀ j, Nat.card (L j) = tOf j * dOf j := fun j =>
      card_eq_card_map_mul_card_subgroupOf M (L j)
    have ht_pow : ∀ j, ∃ k ≤ e, tOf j = q ^ k := by
      intro j
      have hdvd : tOf j ∣ q ^ e := by
        rw [← hQ]
        exact Subgroup.card_subgroup_dvd_card ((L j).map π)
      exact (Nat.dvd_prime_pow hq).mp hdvd
    let kOf (j : ℕ) : ℕ := Classical.choose (ht_pow j)
    have hkOf_spec : ∀ j, kOf j ≤ e ∧ tOf j = q ^ (kOf j) := fun j =>
      Classical.choose_spec (ht_pow j)
    let Sx (x : Q ⧸ M) : Finset ℕ :=
      (s.filter (fun j => x ∈ (Finset.univ.filter (· ∈ (L j).map π)).image (π (a j) * ·))).image dOf
    have hfiber_bound : ∀ x : Q ⧸ M,
        (∑ d ∈ Sx x, (d : ℚ)) ≤ eulerProd (Nat.card M) * ((W.filter (fun g => π g = x)).card : ℚ) := by
      intro x
      by_cases hSx : Sx x = ∅
      · rw [hSx, Finset.sum_empty]
        exact mul_nonneg (le_of_lt (eulerProd_pos _)) (Nat.cast_nonneg _)
      · obtain ⟨rx, hrx⟩ := QuotientGroup.mk'_surjective M x
        have hex : ∀ d ∈ Sx x, ∃ j ∈ s, dOf j = d ∧
            ∃ g ∈ (Finset.univ.filter (· ∈ L j)).image (a j * ·), π g = x := by
          intro d hd
          rcases Finset.mem_image.mp hd with ⟨j, hjf, rfl⟩
          rcases Finset.mem_filter.mp hjf with ⟨hjs, hxj⟩
          rcases Finset.mem_image.mp hxj with ⟨y, hy, hyx⟩
          rcases (Finset.mem_filter.mp hy).2 with ⟨h, hh, rfl⟩
          refine ⟨j, hjs, rfl, a j * h, ?_, ?_⟩
          · exact Finset.mem_image.mpr ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ h, hh⟩, rfl⟩
          · rw [map_mul]; exact hyx
        obtain ⟨d₀, hd₀⟩ := Finset.nonempty_iff_ne_empty.mpr hSx
        let j₀ : ℕ := Classical.choose (hex d₀ hd₀)
        let jOf : ℕ → ℕ := fun d => if h : d ∈ Sx x then Classical.choose (hex d h) else j₀
        have hjOf_mem : ∀ d (hd : d ∈ Sx x), jOf d ∈ s := fun d hd => by
          simp only [jOf, dif_pos hd]; exact (Classical.choose_spec (hex d hd)).1
        have hjOf_d : ∀ d (hd : d ∈ Sx x), dOf (jOf d) = d := fun d hd => by
          simp only [jOf, dif_pos hd]; exact (Classical.choose_spec (hex d hd)).2.1
        have hjOf_g : ∀ d (hd : d ∈ Sx x),
            ∃ g ∈ (Finset.univ.filter (· ∈ L (jOf d))).image (a (jOf d) * ·), π g = x :=
          fun d hd => by simp only [jOf, dif_pos hd]; exact (Classical.choose_spec (hex d hd)).2.2
        let repM : ℕ → M := fun d =>
          if h : d ∈ Sx x then
            ⟨rx⁻¹ * Classical.choose (hjOf_g d h), by
              rw [← QuotientGroup.eq_one_iff]
              change π (rx⁻¹ * Classical.choose (hjOf_g d h)) = 1
              rw [map_mul, map_inv, hrx, (Classical.choose_spec (hjOf_g d h)).2, inv_mul_cancel]⟩
          else 1
        let subM : ℕ → Subgroup M := fun d => (L (jOf d)).subgroupOf M
        have hinjM : Set.InjOn (fun d => Nat.card (subM d)) (Sx x : Set ℕ) := by
          intro d₁ hd₁ d₂ hd₂ heq
          dsimp only at heq
          have h1 : Nat.card (subM d₁) = d₁ := hjOf_d d₁ hd₁
          have h2 : Nat.card (subM d₂) = d₂ := hjOf_d d₂ hd₂
          omega
        have hihM := ih (Sx x) repM subM hinjM
        rw [card_coset_union_eq_finset] at hihM
        have hsum_eq : (∑ d ∈ Sx x, (Nat.card (subM d) : ℚ)) = ∑ d ∈ Sx x, (d : ℚ) :=
          Finset.sum_congr rfl (fun d hd => by exact_mod_cast hjOf_d d hd)
        let UM : Finset M := (Sx x).biUnion (fun d => (Finset.univ.filter (· ∈ subM d)).image (repM d * ·))
        have hcard_le : UM.card ≤ (W.filter (fun g => π g = x)).card := by
          have hinj_map : Function.Injective (fun m : M => rx * (m : Q)) := fun m₁ m₂ heq =>
            Subtype.ext (mul_left_cancel heq)
          rw [← Finset.card_image_of_injective UM hinj_map]
          apply Finset.card_le_card
          intro g hg
          rcases Finset.mem_image.mp hg with ⟨m, hm, rfl⟩
          rcases Finset.mem_biUnion.mp hm with ⟨d, hd, hmd⟩
          rcases Finset.mem_image.mp hmd with ⟨k, hk, rfl⟩
          have hk_sub : (k : Q) ∈ L (jOf d) := (Finset.mem_filter.mp hk).2
          let g₀ := Classical.choose (hjOf_g d hd)
          have hg₀_mem : g₀ ∈ (Finset.univ.filter (· ∈ L (jOf d))).image (a (jOf d) * ·) :=
            (Classical.choose_spec (hjOf_g d hd)).1
          rcases Finset.mem_image.mp hg₀_mem with ⟨h₀, hh₀, hh₀_eq⟩
          have hh₀_L : h₀ ∈ L (jOf d) := (Finset.mem_filter.mp hh₀).2
          have hval : rx * ((repM d * k : M) : Q) = a (jOf d) * (h₀ * (k : Q)) := by
            change rx * ((repM d : Q) * (k : Q)) = _
            have hrep : (repM d : Q) = rx⁻¹ * g₀ := by simp [repM, dif_pos hd, g₀]
            rw [hrep, ← hh₀_eq]; group
          rw [Finset.mem_filter]
          refine ⟨?_, ?_⟩
          · rw [Finset.mem_biUnion]
            refine ⟨jOf d, hjOf_mem d hd, Finset.mem_image.mpr ⟨h₀ * (k : Q), ?_, hval.symm⟩⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (L (jOf d)).mul_mem hh₀_L hk_sub⟩
          · have h1 : π ((repM d * k : M) : Q) = 1 :=
              (QuotientGroup.eq_one_iff _).mpr (repM d * k).2
            rw [map_mul, hrx, h1, mul_one]
        rw [hsum_eq] at hihM
        exact le_trans hihM (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard_le) (le_of_lt (eulerProd_pos _)))
    have hsum_all :
        (∑ d ∈ s.image dOf, (d : ℚ) * ((Finset.univ.filter (fun x : Q ⧸ M => d ∈ Sx x)).card : ℚ)) ≤
          eulerProd (Nat.card M) * (W.card : ℚ) := by
      have hcardW : (∑ x : Q ⧸ M, (W.filter (fun g => π g = x)).card) = W.card := by
        simpa using (Finset.card_eq_sum_card_fiberwise (f := π) (s := W) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)).symm
      have hswap : (∑ x : Q ⧸ M, ∑ d ∈ Sx x, (d : ℚ)) =
          ∑ d ∈ s.image dOf, (d : ℚ) * ((Finset.univ.filter (fun x : Q ⧸ M => d ∈ Sx x)).card : ℚ) := by
        have hsubSx : ∀ x : Q ⧸ M, Sx x ⊆ s.image dOf := fun x =>
          Finset.image_subset_image (Finset.filter_subset _ _)
        calc
          ∑ x : Q ⧸ M, ∑ d ∈ Sx x, (d : ℚ)
              = ∑ x : Q ⧸ M, ∑ d ∈ s.image dOf, if d ∈ Sx x then (d : ℚ) else 0 := by
                apply Finset.sum_congr rfl; intro x _
                rw [← Finset.sum_filter]; congr 1; ext d
                simp only [Finset.mem_filter]
                exact ⟨fun hd => ⟨hsubSx x hd, hd⟩, fun h => h.2⟩
          _ = ∑ d ∈ s.image dOf, ∑ x : Q ⧸ M, if d ∈ Sx x then (d : ℚ) else 0 := Finset.sum_comm
          _ = ∑ d ∈ s.image dOf, (d : ℚ) * ((Finset.univ.filter (fun x : Q ⧸ M => d ∈ Sx x)).card : ℚ) := by
                apply Finset.sum_congr rfl; intro d _
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [← hswap]
      calc
        ∑ x : Q ⧸ M, ∑ d ∈ Sx x, (d : ℚ)
            ≤ ∑ x : Q ⧸ M, eulerProd (Nat.card M) * ((W.filter (fun g => π g = x)).card : ℚ) :=
              Finset.sum_le_sum (fun x _ => hfiber_bound x)
        _ = eulerProd (Nat.card M) * ∑ x : Q ⧸ M, ((W.filter (fun g => π g = x)).card : ℚ) := by
              rw [Finset.mul_sum]
        _ = eulerProd (Nat.card M) * (W.card : ℚ) := by congr 1; exact_mod_cast hcardW
    have hgroup : (∑ j ∈ s, (Nat.card (L j) : ℚ)) ≤
        ((q : ℚ) / ((q : ℚ) - 1)) *
          ∑ d ∈ s.image dOf, (d : ℚ) * ((Finset.univ.filter (fun x : Q ⧸ M => d ∈ Sx x)).card : ℚ) := by
      have hpart : (∑ j ∈ s, (Nat.card (L j) : ℚ)) =
          ∑ d ∈ s.image dOf, ∑ j ∈ s.filter (fun j => dOf j = d), (Nat.card (L j) : ℚ) := by
        simpa using (Finset.sum_fiberwise_of_maps_to (s := s) (t := s.image dOf)
          (g := dOf) (fun j hj => Finset.mem_image_of_mem dOf hj) (fun j => (Nat.card (L j) : ℚ))).symm
      rw [hpart, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro d hd
      let Jd := s.filter (fun j => dOf j = d)
      have hJd_ne : Jd.Nonempty := by
        rcases Finset.mem_image.mp hd with ⟨j, hj, rfl⟩
        exact ⟨j, Finset.mem_filter.mpr ⟨hj, rfl⟩⟩
      obtain ⟨jstar, hjstar_mem, hjstar_max⟩ := Finset.exists_max_image Jd kOf hJd_ne
      have hjstar_s : jstar ∈ s := (Finset.mem_filter.mp hjstar_mem).1
      have hjstar_d : dOf jstar = d := (Finset.mem_filter.mp hjstar_mem).2
      have hkinj : Set.InjOn kOf (Jd : Set ℕ) := by
        intro j₁ hj₁ j₂ hj₂ hkeq
        apply hinj (Finset.mem_filter.mp hj₁).1 (Finset.mem_filter.mp hj₂).1
        dsimp only
        rw [hcard_fac j₁, hcard_fac j₂, (hkOf_spec j₁).2, (hkOf_spec j₂).2, hkeq,
            (Finset.mem_filter.mp hj₁).2, (Finset.mem_filter.mp hj₂).2]
      have hgeom : (∑ j ∈ Jd, ((q ^ (kOf j) : ℕ) : ℚ)) ≤
          ((q : ℚ) / ((q : ℚ) - 1)) * ((q ^ (kOf jstar) : ℕ) : ℚ) := by
        rw [← Finset.sum_image (f := fun k => ((q ^ k : ℕ) : ℚ)) hkinj]
        refine le_of_lt (sum_prime_pow_lt hq.two_le ?_)
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
        exact hjstar_max j hj
      have hcnt : q ^ (kOf jstar) ≤ (Finset.univ.filter (fun x : Q ⧸ M => d ∈ Sx x)).card := by
        let Cstar : Finset (Q ⧸ M) :=
          (Finset.univ.filter (· ∈ (L jstar).map π)).image (π (a jstar) * ·)
        have hCstar_card : Cstar.card = q ^ (kOf jstar) := by
          rw [Finset.card_image_of_injective _ (mul_right_injective (π (a jstar))), ← (hkOf_spec jstar).2]
          simp [tOf, Nat.card_eq_fintype_card, Fintype.card_subtype]
        rw [← hCstar_card]
        apply Finset.card_le_card
        intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, Finset.mem_image.mpr
          ⟨jstar, Finset.mem_filter.mpr ⟨hjstar_s, hx⟩, hjstar_d⟩⟩
      have hsum_Jd : (∑ j ∈ Jd, (Nat.card (L j) : ℚ)) =
          (d : ℚ) * ∑ j ∈ Jd, ((q ^ (kOf j) : ℕ) : ℚ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [hcard_fac j, (hkOf_spec j).2, (Finset.mem_filter.mp hj).2, Nat.cast_mul, mul_comm]
      have hq_pos : (0 : ℚ) ≤ (q : ℚ) / ((q : ℚ) - 1) := by
        have : (1 : ℚ) < (q : ℚ) := by exact_mod_cast hq.one_lt
        have : (0 : ℚ) < (q : ℚ) - 1 := by linarith
        positivity
      rw [hsum_Jd]
      calc
        (d : ℚ) * ∑ j ∈ Jd, ((q ^ (kOf j) : ℕ) : ℚ)
            ≤ (d : ℚ) * (((q : ℚ) / ((q : ℚ) - 1)) * ((q ^ (kOf jstar) : ℕ) : ℚ)) :=
              mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg d)
        _ = ((q : ℚ) / ((q : ℚ) - 1)) * ((d : ℚ) * ((q ^ (kOf jstar) : ℕ) : ℚ)) := by ring
        _ ≤ ((q : ℚ) / ((q : ℚ) - 1)) *
              ((d : ℚ) * ((Finset.univ.filter (fun x : Q ⧸ M => d ∈ Sx x)).card : ℚ)) := by
              gcongr
    have hQcard : Nat.card Q = q ^ e * Nat.card M := by
      have := Subgroup.card_mul_index M
      rw [Subgroup.index_eq_card, hQ] at this; linarith
    have hcop : (q ^ e).Coprime (Nat.card M) :=
      (hq.coprime_iff_not_dvd.mpr hM).pow_left e
    have heuler : eulerProd (Nat.card Q) = ((q : ℚ) / ((q : ℚ) - 1)) * eulerProd (Nat.card M) := by
      rw [hQcard, eulerProd_mul_of_coprime (pow_ne_zero e hq.ne_zero)
          (ne_of_gt (Nat.card_pos (α := M))) hcop, eulerProd_prime_pow hq he]
    have hq_pos : (0 : ℚ) ≤ (q : ℚ) / ((q : ℚ) - 1) := by
      have : (1 : ℚ) < (q : ℚ) := by exact_mod_cast hq.one_lt
      have : (0 : ℚ) < (q : ℚ) - 1 := by linarith
      positivity
    calc
      ∑ j ∈ s, (Nat.card (L j) : ℚ)
          ≤ ((q : ℚ) / ((q : ℚ) - 1)) *
              ∑ d ∈ s.image dOf, (d : ℚ) * ((Finset.univ.filter (fun x : Q ⧸ M => d ∈ Sx x)).card : ℚ) :=
            hgroup
      _ ≤ ((q : ℚ) / ((q : ℚ) - 1)) * (eulerProd (Nat.card M) * (W.card : ℚ)) :=
            mul_le_mul_of_nonneg_left hsum_all hq_pos
      _ = eulerProd (Nat.card Q) * (W.card : ℚ) := by rw [heuler]; ring

/-- **Coset-Union Ratio Bound for Hall-Tower Groups (universe-polymorphic in `J`):**
For any Hall-tower group `Q` and any family of left cosets `{a_j L_j : j ∈ s}` with pairwise
distinct subgroup cardinalities `|L_j|`,
`∑_{j ∈ s} |L_j| ≤ eulerProd(|Q|) * |⋃_{j ∈ s} a_j L_j|`. -/
theorem coset_union_bound_of_hasHallTower.{u, w}
    {Q : Type u} [Group Q] [Finite Q] (ht : HasHallTower Q)
    {J : Type w} (s : Finset J) (a : J → Q) (L : J → Subgroup Q)
    (hinj : Set.InjOn (fun j => Nat.card (L j)) (s : Set J)) :
    (∑ j ∈ s, (Nat.card (L j) : ℚ)) ≤
      eulerProd (Nat.card Q) * (Set.ncard (⋃ j ∈ s, a j • (L j : Set Q)) : ℚ) := by
  classical
  by_cases hs : s = ∅
  · subst hs; simp
  · obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    let f : J → ℕ := fun j => Nat.card (L j)
    let t : Finset ℕ := s.image f
    let invF : ℕ → J := fun n => if h : n ∈ t then Classical.choose (Finset.mem_image.mp h) else j₀
    have hinv_mem : ∀ n (hn : n ∈ t), invF n ∈ s ∧ f (invF n) = n := fun n hn => by
      simp only [invF, dif_pos hn]; exact Classical.choose_spec (Finset.mem_image.mp hn)
    have hinv_left : ∀ j ∈ s, invF (f j) = j := fun j hj => by
      have hmem : f j ∈ t := Finset.mem_image_of_mem f hj
      exact hinj (hinv_mem (f j) hmem).1 hj (hinv_mem (f j) hmem).2
    let a' : ℕ → Q := fun n => a (invF n)
    let L' : ℕ → Subgroup Q := fun n => L (invF n)
    have hinj' : Set.InjOn (fun n => Nat.card (L' n)) (t : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ heq
      have h1 : Nat.card (L' n₁) = n₁ := (hinv_mem n₁ hn₁).2
      have h2 : Nat.card (L' n₂) = n₂ := (hinv_mem n₂ hn₂).2
      dsimp only at heq
      exact h1.symm.trans (heq.trans h2)
    have hbound := coset_union_bound_of_hasHallTower_nat ht t a' L' hinj'
    have hsum : (∑ j ∈ s, (Nat.card (L j) : ℚ)) = ∑ n ∈ t, (Nat.card (L' n) : ℚ) := by
      rw [Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro j hj
      exact congrArg Nat.cast (congrArg (fun k => Nat.card (L k)) (hinv_left j hj).symm)
    have hunion : (⋃ j ∈ s, a j • (L j : Set Q)) = (⋃ n ∈ t, a' n • (L' n : Set Q)) := by
      ext g
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨j, hj, hg⟩
        refine ⟨f j, Finset.mem_image_of_mem f hj, ?_⟩
        simpa only [a', L', hinv_left j hj] using hg
      · rintro ⟨n, hn, hg⟩
        exact ⟨invF n, (hinv_mem n hn).1, hg⟩
    rw [hsum, hunion]
    exact hbound

/-- Strict version of `coset_union_bound_of_hasHallTower` when `s.Nonempty` and `1 < Nat.card Q`. -/
theorem coset_union_bound_strict_of_hasHallTower.{u}
    {Q : Type u} [Group Q] [Finite Q] (ht : HasHallTower Q) (hgt : 1 < Nat.card Q)
    {J : Type*} (s : Finset J) (hs : s.Nonempty) (a : J → Q) (L : J → Subgroup Q)
    (hinj : Set.InjOn (fun j => Nat.card (L j)) (s : Set J)) :
    (∑ j ∈ s, (Nat.card (L j) : ℚ)) <
      eulerProd (Nat.card Q) * (Set.ncard (⋃ j ∈ s, a j • (L j : Set Q)) : ℚ) := by
  classical
  haveI : Fintype Q := Fintype.ofFinite Q
  cases ht with
  | one _ h1 => omega
  | step _ M q e hq he hQ hM ih =>
    haveI : Fintype M := Fintype.ofFinite M
    haveI : Fintype (Q ⧸ M) := Fintype.ofFinite (Q ⧸ M)
    rw [card_coset_union_eq_finset]
    let π : Q →* Q ⧸ M := QuotientGroup.mk' M
    let W : Finset Q := s.biUnion (fun j => (Finset.univ.filter (· ∈ L j)).image (a j * ·))
    let dOf (j : J) : ℕ := Nat.card ((L j).subgroupOf M)
    let tOf (j : J) : ℕ := Nat.card ((L j).map π)
    have hcard_fac : ∀ j, Nat.card (L j) = tOf j * dOf j := fun j =>
      card_eq_card_map_mul_card_subgroupOf M (L j)
    have ht_pow : ∀ j, ∃ k ≤ e, tOf j = q ^ k := fun j =>
      (Nat.dvd_prime_pow hq).mp (by rw [← hQ]; exact Subgroup.card_subgroup_dvd_card ((L j).map π))
    let kOf (j : J) : ℕ := Classical.choose (ht_pow j)
    have hkOf_spec : ∀ j, kOf j ≤ e ∧ tOf j = q ^ (kOf j) := fun j =>
      Classical.choose_spec (ht_pow j)
    let Sx (x : Q ⧸ M) : Finset ℕ :=
      (s.filter (fun j => x ∈ (Finset.univ.filter (· ∈ (L j).map π)).image (π (a j) * ·))).image dOf
    have hfiber_bound : ∀ x : Q ⧸ M,
        (∑ d ∈ Sx x, (d : ℚ)) ≤ eulerProd (Nat.card M) * ((W.filter (fun g => π g = x)).card : ℚ) := by
      intro x
      by_cases hSx : Sx x = ∅
      · rw [hSx, Finset.sum_empty]
        exact mul_nonneg (le_of_lt (eulerProd_pos _)) (Nat.cast_nonneg _)
      · obtain ⟨rx, hrx⟩ := QuotientGroup.mk'_surjective M x
        have hex : ∀ d ∈ Sx x, ∃ j ∈ s, dOf j = d ∧
            ∃ g ∈ (Finset.univ.filter (· ∈ L j)).image (a j * ·), π g = x := by
          intro d hd
          rcases Finset.mem_image.mp hd with ⟨j, hjf, rfl⟩
          rcases Finset.mem_filter.mp hjf with ⟨hjs, hxj⟩
          rcases Finset.mem_image.mp hxj with ⟨y, hy, hyx⟩
          rcases (Finset.mem_filter.mp hy).2 with ⟨h, hh, rfl⟩
          refine ⟨j, hjs, rfl, a j * h, ?_, ?_⟩
          · exact Finset.mem_image.mpr ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ h, hh⟩, rfl⟩
          · rw [map_mul]; exact hyx
        obtain ⟨d₀, hd₀⟩ := Finset.nonempty_iff_ne_empty.mpr hSx
        let j₀ : J := Classical.choose (hex d₀ hd₀)
        let jOf : ℕ → J := fun d => if h : d ∈ Sx x then Classical.choose (hex d h) else j₀
        have hjOf_mem : ∀ d (hd : d ∈ Sx x), jOf d ∈ s := fun d hd => by
          simp only [jOf, dif_pos hd]; exact (Classical.choose_spec (hex d hd)).1
        have hjOf_d : ∀ d (hd : d ∈ Sx x), dOf (jOf d) = d := fun d hd => by
          simp only [jOf, dif_pos hd]; exact (Classical.choose_spec (hex d hd)).2.1
        have hjOf_g : ∀ d (hd : d ∈ Sx x),
            ∃ g ∈ (Finset.univ.filter (· ∈ L (jOf d))).image (a (jOf d) * ·), π g = x :=
          fun d hd => by simp only [jOf, dif_pos hd]; exact (Classical.choose_spec (hex d hd)).2.2
        let repM : ℕ → M := fun d =>
          if h : d ∈ Sx x then
            ⟨rx⁻¹ * Classical.choose (hjOf_g d h), by
              rw [← QuotientGroup.eq_one_iff]
              change π (rx⁻¹ * Classical.choose (hjOf_g d h)) = 1
              rw [map_mul, map_inv, hrx, (Classical.choose_spec (hjOf_g d h)).2, inv_mul_cancel]⟩
          else 1
        let subM : ℕ → Subgroup M := fun d => (L (jOf d)).subgroupOf M
        have hinjM : Set.InjOn (fun d => Nat.card (subM d)) (Sx x : Set ℕ) := by
          intro d₁ hd₁ d₂ hd₂ heq
          dsimp only at heq
          have h1 : Nat.card (subM d₁) = d₁ := hjOf_d d₁ hd₁
          have h2 : Nat.card (subM d₂) = d₂ := hjOf_d d₂ hd₂
          omega
        have hihM := coset_union_bound_of_hasHallTower ih (Sx x) repM subM hinjM
        rw [card_coset_union_eq_finset] at hihM
        have hsum_eq : (∑ d ∈ Sx x, (Nat.card (subM d) : ℚ)) = ∑ d ∈ Sx x, (d : ℚ) :=
          Finset.sum_congr rfl (fun d hd => by exact_mod_cast hjOf_d d hd)
        let UM : Finset M := (Sx x).biUnion (fun d => (Finset.univ.filter (· ∈ subM d)).image (repM d * ·))
        have hcard_le : UM.card ≤ (W.filter (fun g => π g = x)).card := by
          have hinj_map : Function.Injective (fun m : M => rx * (m : Q)) := fun m₁ m₂ heq =>
            Subtype.ext (mul_left_cancel heq)
          rw [← Finset.card_image_of_injective UM hinj_map]
          apply Finset.card_le_card
          intro g hg
          rcases Finset.mem_image.mp hg with ⟨m, hm, rfl⟩
          rcases Finset.mem_biUnion.mp hm with ⟨d, hd, hmd⟩
          rcases Finset.mem_image.mp hmd with ⟨k, hk, rfl⟩
          have hk_sub : (k : Q) ∈ L (jOf d) := (Finset.mem_filter.mp hk).2
          let g₀ := Classical.choose (hjOf_g d hd)
          have hg₀_mem : g₀ ∈ (Finset.univ.filter (· ∈ L (jOf d))).image (a (jOf d) * ·) :=
            (Classical.choose_spec (hjOf_g d hd)).1
          rcases Finset.mem_image.mp hg₀_mem with ⟨h₀, hh₀, hh₀_eq⟩
          have hh₀_L : h₀ ∈ L (jOf d) := (Finset.mem_filter.mp hh₀).2
          have hval : rx * ((repM d * k : M) : Q) = a (jOf d) * (h₀ * (k : Q)) := by
            change rx * ((repM d : Q) * (k : Q)) = _
            have hrep : (repM d : Q) = rx⁻¹ * g₀ := by simp [repM, dif_pos hd, g₀]
            rw [hrep, ← hh₀_eq]; group
          rw [Finset.mem_filter]
          refine ⟨?_, ?_⟩
          · rw [Finset.mem_biUnion]
            refine ⟨jOf d, hjOf_mem d hd, Finset.mem_image.mpr ⟨h₀ * (k : Q), ?_, hval.symm⟩⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (L (jOf d)).mul_mem hh₀_L hk_sub⟩
          · have h1 : π ((repM d * k : M) : Q) = 1 :=
              (QuotientGroup.eq_one_iff _).mpr (repM d * k).2
            rw [map_mul, hrx, h1, mul_one]
        rw [hsum_eq] at hihM
        exact le_trans hihM (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard_le) (le_of_lt (eulerProd_pos _)))
    have hsum_all :
        (∑ d ∈ s.image dOf, (d : ℚ) * ((Finset.univ.filter (fun x : Q ⧸ M => d ∈ Sx x)).card : ℚ)) ≤
          eulerProd (Nat.card M) * (W.card : ℚ) := by
      have hcardW : (∑ x : Q ⧸ M, (W.filter (fun g => π g = x)).card) = W.card := by
        simpa using (Finset.card_eq_sum_card_fiberwise (f := π) (s := W) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)).symm
      have hswap : (∑ x : Q ⧸ M, ∑ d ∈ Sx x, (d : ℚ)) =
          ∑ d ∈ s.image dOf, (d : ℚ) * ((Finset.univ.filter (fun x : Q ⧸ M => d ∈ Sx x)).card : ℚ) := by
        have hsubSx : ∀ x : Q ⧸ M, Sx x ⊆ s.image dOf := fun x =>
          Finset.image_subset_image (Finset.filter_subset _ _)
        calc
          ∑ x : Q ⧸ M, ∑ d ∈ Sx x, (d : ℚ)
              = ∑ x : Q ⧸ M, ∑ d ∈ s.image dOf, if d ∈ Sx x then (d : ℚ) else 0 := by
                apply Finset.sum_congr rfl; intro x _
                rw [← Finset.sum_filter]; congr 1; ext d
                simp only [Finset.mem_filter]
                exact ⟨fun hd => ⟨hsubSx x hd, hd⟩, fun h => h.2⟩
          _ = ∑ d ∈ s.image dOf, ∑ x : Q ⧸ M, if d ∈ Sx x then (d : ℚ) else 0 := Finset.sum_comm
          _ = ∑ d ∈ s.image dOf, (d : ℚ) * ((Finset.univ.filter (fun x : Q ⧸ M => d ∈ Sx x)).card : ℚ) := by
                apply Finset.sum_congr rfl; intro d _
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [← hswap]
      calc
        ∑ x : Q ⧸ M, ∑ d ∈ Sx x, (d : ℚ)
            ≤ ∑ x : Q ⧸ M, eulerProd (Nat.card M) * ((W.filter (fun g => π g = x)).card : ℚ) :=
              Finset.sum_le_sum (fun x _ => hfiber_bound x)
        _ = eulerProd (Nat.card M) * ∑ x : Q ⧸ M, ((W.filter (fun g => π g = x)).card : ℚ) := by
              rw [Finset.mul_sum]
        _ = eulerProd (Nat.card M) * (W.card : ℚ) := by congr 1; exact_mod_cast hcardW
    have hgroup_lt : (∑ j ∈ s, (Nat.card (L j) : ℚ)) <
        ((q : ℚ) / ((q : ℚ) - 1)) *
          ∑ d ∈ s.image dOf, (d : ℚ) * ((Finset.univ.filter (fun x : Q ⧸ M => d ∈ Sx x)).card : ℚ) := by
      have hpart : (∑ j ∈ s, (Nat.card (L j) : ℚ)) =
          ∑ d ∈ s.image dOf, ∑ j ∈ s.filter (fun j => dOf j = d), (Nat.card (L j) : ℚ) := by
        simpa using (Finset.sum_fiberwise_of_maps_to (s := s) (t := s.image dOf)
          (g := dOf) (fun j hj => Finset.mem_image_of_mem dOf hj) (fun j => (Nat.card (L j) : ℚ))).symm
      rw [hpart, Finset.mul_sum]
      apply Finset.sum_lt_sum_of_nonempty (hs.image dOf)
      intro d hd
      let Jd := s.filter (fun j => dOf j = d)
      have hJd_ne : Jd.Nonempty := by
        rcases Finset.mem_image.mp hd with ⟨j, hj, rfl⟩
        exact ⟨j, Finset.mem_filter.mpr ⟨hj, rfl⟩⟩
      obtain ⟨jstar, hjstar_mem, hjstar_max⟩ := Finset.exists_max_image Jd kOf hJd_ne
      have hjstar_s : jstar ∈ s := (Finset.mem_filter.mp hjstar_mem).1
      have hjstar_d : dOf jstar = d := (Finset.mem_filter.mp hjstar_mem).2
      have hd_pos : (0 : ℚ) < (d : ℚ) := by
        rw [← hjstar_d]; exact_mod_cast (Nat.card_pos (α := (L jstar).subgroupOf M))
      have hkinj : Set.InjOn kOf (Jd : Set J) := by
        intro j₁ hj₁ j₂ hj₂ hkeq
        apply hinj (Finset.mem_filter.mp hj₁).1 (Finset.mem_filter.mp hj₂).1
        dsimp only
        rw [hcard_fac j₁, hcard_fac j₂, (hkOf_spec j₁).2, (hkOf_spec j₂).2, hkeq,
            (Finset.mem_filter.mp hj₁).2, (Finset.mem_filter.mp hj₂).2]
      have hgeom : (∑ j ∈ Jd, ((q ^ (kOf j) : ℕ) : ℚ)) <
          ((q : ℚ) / ((q : ℚ) - 1)) * ((q ^ (kOf jstar) : ℕ) : ℚ) := by
        rw [← Finset.sum_image (f := fun k => ((q ^ k : ℕ) : ℚ)) hkinj]
        refine sum_prime_pow_lt hq.two_le ?_
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
        exact hjstar_max j hj
      have hcnt : q ^ (kOf jstar) ≤ (Finset.univ.filter (fun x : Q ⧸ M => d ∈ Sx x)).card := by
        let Cstar : Finset (Q ⧸ M) :=
          (Finset.univ.filter (· ∈ (L jstar).map π)).image (π (a jstar) * ·)
        have hCstar_card : Cstar.card = q ^ (kOf jstar) := by
          rw [Finset.card_image_of_injective _ (mul_right_injective (π (a jstar))), ← (hkOf_spec jstar).2]
          simp [tOf, Nat.card_eq_fintype_card, Fintype.card_subtype]
        rw [← hCstar_card]
        apply Finset.card_le_card
        intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, Finset.mem_image.mpr
          ⟨jstar, Finset.mem_filter.mpr ⟨hjstar_s, hx⟩, hjstar_d⟩⟩
      have hsum_Jd : (∑ j ∈ Jd, (Nat.card (L j) : ℚ)) =
          (d : ℚ) * ∑ j ∈ Jd, ((q ^ (kOf j) : ℕ) : ℚ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [hcard_fac j, (hkOf_spec j).2, (Finset.mem_filter.mp hj).2, Nat.cast_mul, mul_comm]
      have hq_pos : (0 : ℚ) ≤ (q : ℚ) / ((q : ℚ) - 1) := by
        have : (1 : ℚ) < (q : ℚ) := by exact_mod_cast hq.one_lt
        have : (0 : ℚ) < (q : ℚ) - 1 := by linarith
        positivity
      rw [hsum_Jd]
      calc
        (d : ℚ) * ∑ j ∈ Jd, ((q ^ (kOf j) : ℕ) : ℚ)
            < (d : ℚ) * (((q : ℚ) / ((q : ℚ) - 1)) * ((q ^ (kOf jstar) : ℕ) : ℚ)) :=
              mul_lt_mul_of_pos_left hgeom hd_pos
        _ = ((q : ℚ) / ((q : ℚ) - 1)) * ((d : ℚ) * ((q ^ (kOf jstar) : ℕ) : ℚ)) := by ring
        _ ≤ ((q : ℚ) / ((q : ℚ) - 1)) *
              ((d : ℚ) * ((Finset.univ.filter (fun x : Q ⧸ M => d ∈ Sx x)).card : ℚ)) := by
              gcongr
    have hQcard : Nat.card Q = q ^ e * Nat.card M := by
      have := Subgroup.card_mul_index M
      rw [Subgroup.index_eq_card, hQ] at this; linarith
    have hcop : (q ^ e).Coprime (Nat.card M) :=
      (hq.coprime_iff_not_dvd.mpr hM).pow_left e
    have heuler : eulerProd (Nat.card Q) = ((q : ℚ) / ((q : ℚ) - 1)) * eulerProd (Nat.card M) := by
      rw [hQcard, eulerProd_mul_of_coprime (pow_ne_zero e hq.ne_zero)
          (ne_of_gt (Nat.card_pos (α := M))) hcop, eulerProd_prime_pow hq he]
    have hq_pos : (0 : ℚ) ≤ (q : ℚ) / ((q : ℚ) - 1) := by
      have : (1 : ℚ) < (q : ℚ) := by exact_mod_cast hq.one_lt
      have : (0 : ℚ) < (q : ℚ) - 1 := by linarith
      positivity
    calc
      ∑ j ∈ s, (Nat.card (L j) : ℚ)
          < ((q : ℚ) / ((q : ℚ) - 1)) *
              ∑ d ∈ s.image dOf, (d : ℚ) * ((Finset.univ.filter (fun x : Q ⧸ M => d ∈ Sx x)).card : ℚ) :=
            hgroup_lt
      _ ≤ ((q : ℚ) / ((q : ℚ) - 1)) * (eulerProd (Nat.card M) * (W.card : ℚ)) :=
            mul_le_mul_of_nonneg_left hsum_all hq_pos
      _ = eulerProd (Nat.card Q) * (W.card : ℚ) := by rw [heuler]; ring

-- ==============================================================================
-- SECTION 3: GENERAL NORMAL p-GROUP DESCENT LEMMA (REUSED FOR Q1 AND Q2!)
-- ==============================================================================

/-- **Normal `p`-Group Descent Lemma:**
If `N ◁ G` has prime-power order `p^e` (`e > 0`), `G ⧸ N` satisfies Herzog–Schönheim,
and every nonempty family of cosets `{a_j L_j}` in `G ⧸ N` with pairwise distinct subgroup
cardinalities satisfies `∑ |L_j| < p * |⋃ a_j L_j|`, then `G` satisfies Herzog–Schönheim. -/
theorem satisfiesHS_of_normal_pgroup_and_bound.{u, v}
    {G : Type u} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (p e : ℕ) (hp : p.Prime) (_he : 0 < e) (hN : Nat.card N = p ^ e)
    (hQ : SatisfiesHS.{u, v} (G ⧸ N))
    (hunion : ∀ {ι : Type v} (J : Finset ι) (a : ι → G ⧸ N) (L : ι → Subgroup (G ⧸ N)),
      J.Nonempty → Set.InjOn (fun j => Nat.card (L j)) (J : Set ι) →
      (∑ j ∈ J, (Nat.card (L j) : ℚ)) <
        (p : ℚ) * (Set.ncard (⋃ j ∈ J, a j • (L j : Set (G ⧸ N))) : ℚ)) :
    SatisfiesHS.{u, v} G := by
  classical
  haveI : Fintype G := Fintype.ofFinite G
  haveI : Fintype N := Fintype.ofFinite N
  haveI : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
  intro ι _ P hcard
  by_contra hdistinct
  push_neg at hdistinct
  let I₁ : Finset ι := Finset.univ.filter (fun i => N ≤ P.parts i)
  let I₂ : Finset ι := Finset.univ.filter (fun i => ¬ N ≤ P.parts i)
  let π : G →* G ⧸ N := QuotientGroup.mk' N
  have hI₂_ne : I₂.Nonempty := by
    by_contra hI₂_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hI₂_empty
    have hall : ∀ i : ι, N ≤ P.parts i := by
      intro i; by_contra hni
      have : i ∈ I₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hni⟩
      rw [hI₂_empty] at this; exact Finset.notMem_empty i this
    let P' : ExactCovering (G ⧸ N) ι :=
      { parts := fun i => (P.parts i).map π
        reps := fun i => π (P.reps i)
        disjoint := by
          intro i _ j _ hij
          rw [Function.onFun, Set.disjoint_left]
          intro q hqi hqj
          rcases hqi with ⟨x, ⟨a, ha, rfl⟩, rfl⟩
          rcases hqj with ⟨y, ⟨b, hb, rfl⟩, hyq⟩
          change π (P.reps j) * π b = π (P.reps i) * π a at hyq
          have hmemN : (P.reps j * b)⁻¹ * (P.reps i * a) ∈ N := by
            rw [← QuotientGroup.eq_one_iff]
            change π ((P.reps j * b)⁻¹ * (P.reps i * a)) = 1
            rw [map_mul, map_inv, map_mul, map_mul, hyq, inv_mul_cancel]
          have h1 : P.reps i * a ∈ P.reps i • (P.parts i : Set G) := ⟨a, ha, rfl⟩
          have h2 : P.reps i * a ∈ P.reps j • (P.parts j : Set G) :=
            ⟨b * ((P.reps j * b)⁻¹ * (P.reps i * a)), (P.parts j).mul_mem hb (hall j hmemN), by
              change P.reps j * (b * ((P.reps j * b)⁻¹ * (P.reps i * a))) = P.reps i * a; group⟩
          exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ i) (Set.mem_univ j) hij) h1 h2
        covers := by
          ext q; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
          rcases QuotientGroup.mk'_surjective N q with ⟨g, rfl⟩
          have hg : g ∈ ⋃ i, P.reps i • (P.parts i : Set G) := by rw [P.covers]; trivial
          rcases Set.mem_iUnion.mp hg with ⟨i, a, ha, rfl⟩
          exact ⟨i, π a, ⟨a, ha, rfl⟩, (map_mul π _ _).symm⟩ }
    obtain ⟨i, j, hij, heq⟩ := hQ ι P' hcard
    have hidx : ∀ k : ι, (P.parts k).index = ((P.parts k).map π).index := by
      intro k
      have hk := index_mul_eq_quotient_mul_inter N (P.parts k)
      have htop : (P.parts k).subgroupOf N = ⊤ := by
        ext x; simp [Subgroup.mem_subgroupOf, hall k x.2]
      rw [htop, Subgroup.index_top, mul_one] at hk; exact hk
    exact hdistinct i j hij (by rw [hidx i, hidx j]; exact heq)
  have hc_ex : ∀ j : ι, ∃ c ≤ e, ((P.parts j).subgroupOf N).index = p ^ c := by
    intro j
    have hdvd : ((P.parts j).subgroupOf N).index ∣ p ^ e := by
      rw [← hN]
      exact ⟨Nat.card ((P.parts j).subgroupOf N), (Subgroup.index_mul_card _).symm⟩
    exact (Nat.dvd_prime_pow hp).mp hdvd
  let cOf (j : ι) : ℕ := Classical.choose (hc_ex j)
  have hc_spec : ∀ j : ι, cOf j ≤ e ∧ ((P.parts j).subgroupOf N).index = p ^ (cOf j) :=
    fun j => Classical.choose_spec (hc_ex j)
  have hc_pos : ∀ j ∈ I₂, 1 ≤ cOf j := by
    intro j hj
    by_contra h0
    have hcz : cOf j = 0 := by omega
    have hind1 : ((P.parts j).subgroupOf N).index = 1 := by rw [(hc_spec j).2, hcz, pow_zero]
    have htop : (P.parts j).subgroupOf N = ⊤ := Subgroup.index_eq_one.mp hind1
    have hNj : N ≤ P.parts j := fun x hx => by
      have : (⟨x, hx⟩ : N) ∈ (P.parts j).subgroupOf N := by rw [htop]; trivial
      exact this
    exact (Finset.mem_filter.mp hj).2 hNj
  obtain ⟨jmax, hjmax_mem, hjmax_max⟩ := Finset.exists_max_image I₂ cOf hI₂_ne
  let cstar : ℕ := cOf jmax
  have hcstar_pos : 1 ≤ cstar := hc_pos jmax hjmax_mem
  have hcstar_le : cstar ≤ e := (hc_spec jmax).1
  let J : Finset ι := I₂.filter (fun j => cOf j = cstar)
  have hJ_ne : J.Nonempty := ⟨jmax, Finset.mem_filter.mpr ⟨hjmax_mem, rfl⟩⟩
  let LOf (j : ι) : Subgroup (G ⧸ N) := (P.parts j).map π
  let aOf (j : ι) : G ⧸ N := π (P.reps j)
  let W : Finset (G ⧸ N) := J.biUnion (fun j => (Finset.univ.filter (· ∈ LOf j)).image (aOf j * ·))
  have hinj_J : Set.InjOn (fun j => Nat.card (LOf j)) (J : Set ι) := by
    intro j₁ hj₁ j₂ hj₂ hceq
    dsimp only at hceq
    by_contra hne
    have hc₁ : cOf j₁ = cstar := (Finset.mem_filter.mp hj₁).2
    have hc₂ : cOf j₂ = cstar := (Finset.mem_filter.mp hj₂).2
    have hq₁ := Subgroup.index_mul_card (LOf j₁)
    have hq₂ := Subgroup.index_mul_card (LOf j₂)
    have hpos : 0 < Nat.card (LOf j₁) := Nat.card_pos
    have hq_eq : (LOf j₁).index = (LOf j₂).index := by
      apply Nat.eq_of_mul_eq_mul_right hpos
      rw [hq₁, ← hq₂, hceq]
    have hn_eq : (P.parts j₁).index = (P.parts j₂).index := by
      rw [index_mul_eq_quotient_mul_inter N (P.parts j₁),
          index_mul_eq_quotient_mul_inter N (P.parts j₂)]
      rw [(hc_spec j₁).2, (hc_spec j₂).2, hc₁, hc₂]
      exact congrArg (· * p ^ cstar) hq_eq
    exact hdistinct j₁ j₂ hne hn_eq
  have hcov_ge_p : ∀ x ∈ W,
      p ≤ (J.filter (fun j => x ∈ (Finset.univ.filter (· ∈ LOf j)).image (aOf j * ·))).card := by
    intro x hx
    obtain ⟨rx, hrx⟩ := QuotientGroup.mk'_surjective N x
    let F : Finset G := Finset.univ.filter (fun g => π g = x)
    have hF_card : F.card = p ^ e := by
      have hset : F = (Finset.univ.filter (· ∈ N)).image (rx * ·) := by
        ext g
        simp only [F, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · intro hπ
          refine ⟨rx⁻¹ * g, ?_, by group⟩
          rw [← QuotientGroup.eq_one_iff]
          change π (rx⁻¹ * g) = 1
          rw [map_mul, map_inv, hrx, hπ, inv_mul_cancel]
        · rintro ⟨n, hn, rfl⟩
          have h1 : π n = 1 := (QuotientGroup.eq_one_iff n).mpr hn
          rw [map_mul, hrx, h1, mul_one]
      rw [hset, Finset.card_image_of_injective _ (mul_right_injective rx), ← hN,
          Nat.card_eq_fintype_card, Fintype.card_subtype]
    rcases Finset.mem_biUnion.mp hx with ⟨j₀, hj₀J, hxj₀⟩
    have hj₀I₂ : j₀ ∈ I₂ := (Finset.mem_filter.mp hj₀J).1
    have hno_I₁ : ∀ i ∈ I₁, ∀ g ∈ F, g ∉ P.reps i • (P.parts i : Set G) := by
      intro i hiI₁ g hgF hgi
      have hNi : N ≤ P.parts i := (Finset.mem_filter.mp hiI₁).2
      rcases Finset.mem_image.mp hxj₀ with ⟨y, hy, hyx⟩
      rcases (Finset.mem_filter.mp hy).2 with ⟨h, hh, rfl⟩
      have hg₀_pi : π (P.reps j₀ * h) = x := by rw [map_mul]; exact hyx
      have hdiffN : g⁻¹ * (P.reps j₀ * h) ∈ N := by
        rw [← QuotientGroup.eq_one_iff]
        change π (g⁻¹ * (P.reps j₀ * h)) = 1
        rw [map_mul, map_inv, (Finset.mem_filter.mp hgF).2, hg₀_pi, inv_mul_cancel]
      rcases hgi with ⟨a, ha, hga⟩
      change P.reps i * a = g at hga
      have h1 : P.reps j₀ * h ∈ P.reps i • (P.parts i : Set G) :=
        ⟨a * (g⁻¹ * (P.reps j₀ * h)), (P.parts i).mul_mem ha (hNi hdiffN), by
          change P.reps i * (a * (g⁻¹ * (P.reps j₀ * h))) = P.reps j₀ * h
          rw [← mul_assoc, hga]; group⟩
      have h2 : P.reps j₀ * h ∈ P.reps j₀ • (P.parts j₀ : Set G) := ⟨h, hh, rfl⟩
      have hij : i ≠ j₀ := by
        intro heq; subst heq; exact (Finset.mem_filter.mp hj₀I₂).2 hNi
      exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ i) (Set.mem_univ j₀) hij) h1 h2
    let hitI₂ : Finset ι :=
      I₂.filter (fun j => x ∈ (Finset.univ.filter (· ∈ LOf j)).image (aOf j * ·))
    have hF_part : F = hitI₂.biUnion (fun j =>
        ((Finset.univ.filter (· ∈ P.parts j)).image (P.reps j * ·)).filter (fun g => π g = x)) := by
      ext g
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_image]
      constructor
      · intro hπ
        have hcov : g ∈ ⋃ i, P.reps i • (P.parts i : Set G) := by rw [P.covers]; trivial
        rcases Set.mem_iUnion.mp hcov with ⟨j, h, hh, hgh⟩
        have hjI₂ : j ∈ I₂ := by
          by_contra hnj
          have hjI₁ : j ∈ I₁ := by
            simp only [I₁, I₂, Finset.mem_filter, Finset.mem_univ, true_and] at hnj ⊢
            exact of_not_not hnj
          exact hno_I₁ j hjI₁ g (Finset.mem_filter.mpr ⟨Finset.mem_univ g, hπ⟩) ⟨h, hh, hgh⟩
        refine ⟨j, Finset.mem_filter.mpr ⟨hjI₂, ?_⟩, ⟨h, hh, hgh⟩, hπ⟩
        refine Finset.mem_image.mpr ⟨π h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨h, hh, rfl⟩⟩, ?_⟩
        change π (P.reps j) * π h = x
        change P.reps j * h = g at hgh
        rw [← map_mul, hgh, hπ]
      · rintro ⟨_, _, _, hπ⟩; exact hπ
    have hF_sum : p ^ e = ∑ j ∈ hitI₂, p ^ (e - cOf j) := by
      rw [← hF_card, hF_part, Finset.card_biUnion]
      · apply Finset.sum_congr rfl
        intro j hj
        have hxj := (Finset.mem_filter.mp hj).2
        rcases Finset.mem_image.mp hxj with ⟨y, hy, hyx⟩
        rcases (Finset.mem_filter.mp hy).2 with ⟨h₀, hh₀, rfl⟩
        have hset : ((Finset.univ.filter (· ∈ P.parts j)).image (P.reps j * ·)).filter (fun g => π g = x) =
            (Finset.univ.filter (· ∈ (P.parts j).subgroupOf N)).image (fun n : N => P.reps j * h₀ * (n : G)) := by
          ext g
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨h, hh, rfl⟩, hπ⟩
            have hmemN : h₀⁻¹ * h ∈ N := by
              rw [← QuotientGroup.eq_one_iff]
              change π (h₀⁻¹ * h) = 1
              have h1 : π (P.reps j) * π h₀ = x := hyx
              have h2 : π (P.reps j) * π h = x := by rw [← map_mul]; exact hπ
              have h3 : π h₀ = π h := mul_left_cancel (h1.trans h2.symm)
              rw [map_mul, map_inv, h3, inv_mul_cancel]
            refine ⟨⟨h₀⁻¹ * h, hmemN⟩, (P.parts j).mul_mem ((P.parts j).inv_mem hh₀) hh, ?_⟩
            change P.reps j * h₀ * (h₀⁻¹ * h) = P.reps j * h; group
          · rintro ⟨n, hn, rfl⟩
            refine ⟨⟨h₀ * (n : G), (P.parts j).mul_mem hh₀ hn, by group⟩, ?_⟩
            have h1 : π (n : G) = 1 := (QuotientGroup.eq_one_iff _).mpr n.2
            rw [map_mul, map_mul, h1, mul_one]; exact hyx
        rw [hset, Finset.card_image_of_injective _ (fun n₁ n₂ heq => Subtype.ext (mul_left_cancel heq))]
        have hcard_inter : Nat.card ((P.parts j).subgroupOf N) = p ^ (e - cOf j) := by
          have hmul := Subgroup.index_mul_card ((P.parts j).subgroupOf N)
          rw [(hc_spec j).2, hN] at hmul
          have hpow : p ^ cOf j * p ^ (e - cOf j) = p ^ e := by
            rw [← pow_add, Nat.add_sub_of_le (hc_spec j).1]
          exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (cOf j)) (hmul.trans hpow.symm)
        rw [← hcard_inter, Nat.card_eq_fintype_card, Fintype.card_subtype]
      · intro i _ j _ hij
        rw [Function.onFun, Finset.disjoint_left]
        intro g hgi hgj
        have h1 := (Finset.mem_filter.mp hgi).1
        have h2 := (Finset.mem_filter.mp hgj).1
        rcases Finset.mem_image.mp h1 with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨b, hb, hba⟩
        exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ i) (Set.mem_univ j) hij)
          ⟨a, (Finset.mem_filter.mp ha).2, rfl⟩ ⟨b, (Finset.mem_filter.mp hb).2, hba⟩
    let hitJ : Finset ι := hitI₂.filter (fun j => cOf j = cstar)
    let hitLt : Finset ι := hitI₂.filter (fun j => cOf j ≠ cstar)
    have hhitJ_eq : hitJ = J.filter (fun j => x ∈ (Finset.univ.filter (· ∈ LOf j)).image (aOf j * ·)) := by
      ext j; simp only [hitJ, hitI₂, J, Finset.mem_filter]; tauto
    have hsplit_sum : ∑ j ∈ hitI₂, p ^ (e - cOf j) =
        (∑ _j ∈ hitJ, p ^ (e - cstar)) + ∑ j ∈ hitLt, p ^ (e - cOf j) := by
      rw [← Finset.sum_filter_add_sum_filter_not hitI₂ (fun j => cOf j = cstar)]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj; rw [(Finset.mem_filter.mp hj).2]
    have hdiv_sum : p ^ cstar = hitJ.card + ∑ j ∈ hitLt, p ^ (cstar - cOf j) := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (e - cstar))
      calc
        p ^ (e - cstar) * p ^ cstar = p ^ e := by rw [← pow_add, Nat.sub_add_cancel hcstar_le]
        _ = (∑ _j ∈ hitJ, p ^ (e - cstar)) + ∑ j ∈ hitLt, p ^ (e - cOf j) := by
            rw [hF_sum, hsplit_sum]
        _ = p ^ (e - cstar) * hitJ.card +
            p ^ (e - cstar) * ∑ j ∈ hitLt, p ^ (cstar - cOf j) := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm, Finset.mul_sum]
            congr 1
            apply Finset.sum_congr rfl
            intro j hj
            have hjI₂ : j ∈ I₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1
            have hle_c : cOf j ≤ cstar := hjmax_max j hjI₂
            rw [← pow_add]
            congr 1
            omega
        _ = p ^ (e - cstar) * (hitJ.card + ∑ j ∈ hitLt, p ^ (cstar - cOf j)) := by ring
    have hp_dvd_lhs : p ∣ p ^ cstar := dvd_pow_self p (by omega)
    have hp_dvd_lt : p ∣ ∑ j ∈ hitLt, p ^ (cstar - cOf j) := by
      apply Finset.dvd_sum
      intro j hj
      have hjI₂ : j ∈ I₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1
      have hle_c : cOf j ≤ cstar := hjmax_max j hjI₂
      have hne_c : cOf j ≠ cstar := (Finset.mem_filter.mp hj).2
      exact dvd_pow_self p (by omega)
    have hp_dvd_hitJ : p ∣ hitJ.card := (Nat.dvd_add_left hp_dvd_lt).mp (hdiv_sum ▸ hp_dvd_lhs)
    have hhitJ_pos : 0 < hitJ.card := by
      refine Finset.card_pos.mpr ⟨j₀, ?_⟩
      rw [hhitJ_eq]
      exact Finset.mem_filter.mpr ⟨hj₀J, hxj₀⟩
    rw [← hhitJ_eq]
    exact Nat.le_of_dvd hhitJ_pos hp_dvd_hitJ
  have hdouble : (p : ℚ) * (W.card : ℚ) ≤ ∑ j ∈ J, (Nat.card (LOf j) : ℚ) := by
    have hnat : p * W.card ≤ ∑ j ∈ J, Nat.card (LOf j) := by
      calc
        p * W.card = ∑ _x ∈ W, p := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ W, (J.filter (fun j => x ∈ (Finset.univ.filter (· ∈ LOf j)).image (aOf j * ·))).card :=
              Finset.sum_le_sum hcov_ge_p
        _ = ∑ j ∈ J, (W.filter (fun x => x ∈ (Finset.univ.filter (· ∈ LOf j)).image (aOf j * ·))).card := by
              simp_rw [Finset.card_filter]
              exact Finset.sum_comm
        _ = ∑ j ∈ J, Nat.card (LOf j) := by
              apply Finset.sum_congr rfl
              intro j hj
              have hsub : (Finset.univ.filter (· ∈ LOf j)).image (aOf j * ·) ⊆ W :=
                Finset.subset_biUnion_of_mem (fun k => (Finset.univ.filter (· ∈ LOf k)).image (aOf k * ·)) hj
              have heq_f : W.filter (fun x => x ∈ (Finset.univ.filter (· ∈ LOf j)).image (aOf j * ·)) =
                  (Finset.univ.filter (· ∈ LOf j)).image (aOf j * ·) := by
                ext x; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hx => hsub hx
              rw [heq_f, Finset.card_image_of_injective _ (mul_right_injective (aOf j)),
                  Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact_mod_cast hnat
  have hlt := hunion J aOf LOf hJ_ne hinj_J
  rw [card_coset_union_eq_finset] at hlt
  exact not_lt_of_ge hdouble hlt

-- ==============================================================================
-- SECTION 4: THEOREM Q1 — ALL FINITE SUPERSOLVABLE GROUPS SATISFY HS!
-- ==============================================================================

/-- A finite group `G` has a normal Sylow tower of supersolvable type if either `|G| = 1`,
or for some prime `p` larger than all prime divisors of `|G ⧸ P|`, `G` has a normal Sylow
`p`-subgroup `P ◁ G` such that `G ⧸ P` also has a supersolvable tower. -/
inductive HasSupersolvableTower.{u} : ∀ (G : Type u) [Group G] [Finite G], Prop
  | one (G : Type u) [Group G] [Finite G] (h : Nat.card G = 1) : HasSupersolvableTower G
  | step (G : Type u) [Group G] [Finite G] (P : Subgroup G) [P.Normal]
      (p e : ℕ) (hp : p.Prime) (he : 0 < e)
      (hP : Nat.card P = p ^ e)
      (hQ_lt : ∀ q ∈ (Nat.card (G ⧸ P)).primeFactors, q < p)
      (ih : HasSupersolvableTower (G ⧸ P)) : HasSupersolvableTower G

/-- Lifting a `HasHallTower` through a normal Hall `p`-subgroup `P ◁ G` (`p ∤ |G ⧸ P|`). -/
theorem hasHallTower_of_normal_sylow.{u}
    {G : Type u} [Group G] [Finite G] (P : Subgroup G) [P.Normal]
    (p e : ℕ) (hp : p.Prime) (he : 0 < e) (hP : Nat.card P = p ^ e)
    (hcop : ¬ p ∣ Nat.card (G ⧸ P))
    (htQ : HasHallTower (G ⧸ P)) : HasHallTower G := by
  classical
  suffices ∀ (Q : Type u) [Group Q] [Finite Q], HasHallTower Q →
      ∀ (G : Type u) [Group G] [Finite G] (P : Subgroup G) [P.Normal]
        (φ : (G ⧸ P) ≃* Q),
        Nat.card P = p ^ e → ¬ p ∣ Nat.card Q → HasHallTower G by
    exact this (G ⧸ P) htQ G P (MulEquiv.refl _) hP hcop
  intro Q _ _ ht
  induction ht with
  | one Q h1 =>
    intro G _ _ P _ φ hP_eq _
    have hcardQ : Nat.card (G ⧸ P) = 1 := by rw [Nat.card_congr φ.toEquiv, h1]
    have hGcard : Nat.card G = p ^ e := by
      have := Subgroup.card_mul_index P
      rw [Subgroup.index_eq_card, hcardQ, hP_eq, mul_one] at this; exact this.symm
    refine HasHallTower.step G (⊥ : Subgroup G) p e hp he ?_ ?_
      (HasHallTower.one (⊥ : Subgroup G) (by simp))
    · have hbot : Nat.card (G ⧸ (⊥ : Subgroup G)) = Nat.card G := by
        rw [← Subgroup.index_eq_card, Subgroup.index_bot]
      rw [hbot, hGcard]
    · simp [hp.ne_one]
  | step Q Mbar q f hq hf hQ_eq hMbar_ndvd _ ih =>
    intro G _ _ P _ φ hP_eq hcopQ
    have hqp : q ≠ p := by
      intro heq; subst heq
      apply hcopQ
      have hQmul : Nat.card (Q ⧸ Mbar) * Nat.card Mbar = Nat.card Q := by
        rw [← Subgroup.index_eq_card, mul_comm]; exact Subgroup.card_mul_index Mbar
      rw [← hQmul, hQ_eq]
      exact dvd_mul_of_dvd_left (dvd_pow_self q (ne_of_gt hf)) _
    let πP : G →* G ⧸ P := QuotientGroup.mk' P
    let M : Subgroup G := Mbar.comap (φ.toMonoidHom.comp πP)
    haveI : M.Normal := Subgroup.Normal.comap ‹Mbar.Normal› (φ.toMonoidHom.comp πP)
    have hP_le_M : P ≤ M := by
      intro x hx
      show φ (πP x) ∈ Mbar
      have h1 : πP x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
      rw [h1, map_one]; exact Mbar.one_mem
    let PM : Subgroup M := P.subgroupOf M
    haveI : PM.Normal := normal_subgroupOf P M
    have hcardPM : Nat.card PM = p ^ e := by
      have heq : Nat.card PM = Nat.card P := Nat.card_congr
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun y => ⟨⟨y.1, hP_le_M y.2⟩, y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [heq, hP_eq]
    let ψ : M →* Mbar :=
      { toFun := fun x => ⟨φ (πP x.1), x.2⟩
        map_one' := by ext; simp
        map_mul' := fun x y => by ext; simp }
    have hψ_surj : Function.Surjective ψ := by
      rintro ⟨y, hy⟩
      obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective P (φ.symm y)
      refine ⟨⟨g, ?_⟩, ?_⟩
      · show φ (πP g) ∈ Mbar; change φ (QuotientGroup.mk' P g) ∈ Mbar; rw [hg, MulEquiv.apply_symm_apply]; exact hy
      · ext; change φ (QuotientGroup.mk' P g) = y; rw [hg, MulEquiv.apply_symm_apply]
    have hψ_ker : ψ.ker = PM := by
      ext ⟨x, hx⟩
      change (⟨φ (πP x), hx⟩ : Mbar) = 1 ↔ x ∈ P
      rw [Subtype.ext_iff]
      change φ (πP x) = 1 ↔ x ∈ P
      rw [EmbeddingLike.map_eq_one_iff]
      exact QuotientGroup.eq_one_iff x
    let eM : (M ⧸ PM) ≃* Mbar :=
      (QuotientGroup.quotientMulEquivOfEq hψ_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj)
    have hcardM : Nat.card M = p ^ e * Nat.card Mbar := by
      have h1 : Nat.card (M ⧸ PM) * Nat.card PM = Nat.card M := by
        rw [← Subgroup.index_eq_card, mul_comm]; exact Subgroup.card_mul_index PM
      rw [Nat.card_congr eM.toEquiv, hcardPM, mul_comm] at h1
      exact h1.symm
    have hcardGM : Nat.card (G ⧸ M) = q ^ f := by
      have hG1 : Nat.card (G ⧸ M) * Nat.card M = Nat.card G := by
        rw [← Subgroup.index_eq_card, mul_comm]; exact Subgroup.card_mul_index M
      have hG2 : Nat.card Q * Nat.card P = Nat.card G := by
        rw [← Nat.card_congr φ.toEquiv, ← Subgroup.index_eq_card, mul_comm]
        exact Subgroup.card_mul_index P
      have hQmul : Nat.card (Q ⧸ Mbar) * Nat.card Mbar = Nat.card Q := by
        rw [← Subgroup.index_eq_card, mul_comm]; exact Subgroup.card_mul_index Mbar
      have hMpos : 0 < Nat.card M := Nat.card_pos
      apply Nat.eq_of_mul_eq_mul_right hMpos
      rw [hG1, ← hG2, ← hQmul, hQ_eq, hP_eq, hcardM]; ring
    have hq_ndvd_M : ¬ q ∣ Nat.card M := by
      rw [hcardM]
      intro hdvd
      rcases hq.dvd_mul.mp hdvd with h1 | h2
      · exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h1))
      · exact hMbar_ndvd h2
    have hp_ndvd_Mbar : ¬ p ∣ Nat.card Mbar := fun hdvd =>
      hcopQ (dvd_trans hdvd (Subgroup.card_subgroup_dvd_card Mbar))
    refine HasHallTower.step G M q f hq hf hcardGM hq_ndvd_M ?_
    exact ih M PM eM hcardPM hp_ndvd_Mbar

/-- Every group with a `HasSupersolvableTower` has a `HasHallTower`. -/
theorem hasSupersolvableTower_to_hasHallTower.{u}
    {G : Type u} [Group G] [Finite G] (hs : HasSupersolvableTower G) : HasHallTower G := by
  induction hs with
  | one G h1 => exact HasHallTower.one G h1
  | step G P p e hp he hP hQ_lt _ ih =>
    have hcop : ¬ p ∣ Nat.card (G ⧸ P) := by
      intro hdvd
      have hmem : p ∈ (Nat.card (G ⧸ P)).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, hdvd, ne_of_gt (Nat.card_pos (α := G ⧸ P))⟩
      exact lt_irrefl p (hQ_lt p hmem)
    exact hasHallTower_of_normal_sylow P p e hp he hP hcop ih

/-- **Every finite group with a normal Sylow tower of supersolvable type satisfies
the Herzog–Schönheim Conjecture.** -/
theorem satisfiesHS_of_hasSupersolvableTower.{u, v}
    {G : Type u} [Group G] [Finite G] (hs : HasSupersolvableTower G) :
    SatisfiesHS.{u, v} G := by
  classical
  induction hs with
  | one G h1 =>
    haveI : Fintype G := Fintype.ofFinite G
    haveI : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp (by
      rw [← Nat.card_eq_fintype_card]; omega)
    exact satisfiesHS_of_subsingleton
  | step G P p e hp he hP hQ_lt hsQ ih =>
    haveI : Fintype (G ⧸ P) := Fintype.ofFinite (G ⧸ P)
    refine satisfiesHS_of_normal_pgroup_and_bound P p e hp he hP ih ?_
    intro ι J a L hJ hinj
    have hbound := coset_union_bound_of_hasHallTower (hasSupersolvableTower_to_hasHallTower hsQ) J a L hinj
    have heuler_lt : eulerProd (Nat.card (G ⧸ P)) < (p : ℚ) :=
      eulerProd_lt_of_primeFactors_lt hp.two_le hQ_lt
    have hW_pos : (0 : ℚ) < (Set.ncard (⋃ j ∈ J, a j • (L j : Set (G ⧸ P))) : ℚ) := by
      rw [card_coset_union_eq_finset]
      obtain ⟨j₀, hj₀⟩ := hJ
      exact_mod_cast (Finset.card_pos.mpr ⟨a j₀, Finset.mem_biUnion.mpr
        ⟨j₀, hj₀, Finset.mem_image.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, (L j₀).one_mem⟩, mul_one _⟩⟩⟩)
    exact lt_of_le_of_lt hbound (mul_lt_mul_of_pos_right heuler_lt hW_pos)

/-- Finite supersolvable groups (inductive chief-series characterization). -/
inductive IsSupersolvable.{u} : ∀ (G : Type u) [Group G] [Finite G], Prop
  | one (G : Type u) [Group G] [Finite G] (h : Nat.card G = 1) : IsSupersolvable G
  | step (G : Type u) [Group G] [Finite G] (N : Subgroup G) [N.Normal]
      (q : ℕ) (hq : q.Prime) (hN : Nat.card N = q)
      (ih : IsSupersolvable (G ⧸ N)) : IsSupersolvable G

/-- Transfer `IsSupersolvable` along a group isomorphism `G₁ ≃* G₂`. -/
theorem isSupersolvable_of_mulEquiv.{u, v} {G₁ : Type u} {G₂ : Type v}
    [Group G₁] [Finite G₁] [Group G₂] [Finite G₂]
    (e : G₁ ≃* G₂) (hs : IsSupersolvable G₂) : IsSupersolvable G₁ := by
  classical
  induction hs generalizing G₁ with
  | one G₂ h1 =>
    exact IsSupersolvable.one G₁ (by rw [Nat.card_congr e.toEquiv, h1])
  | step G₂ N q hq hN _ ih =>
    let N₁ : Subgroup G₁ := N.comap e.toMonoidHom
    haveI : N₁.Normal := Subgroup.Normal.comap ‹N.Normal› e.toMonoidHom
    let eN : N₁ ≃* N :=
      { toFun := fun x => ⟨e x.1, x.2⟩
        invFun := fun y => ⟨e.symm y.1, by simp [N₁, y.2]⟩
        left_inv := fun _ => by ext; simp
        right_inv := fun _ => by ext; simp
        map_mul' := fun _ _ => by ext; simp }
    have hcardN₁ : Nat.card N₁ = q := (Nat.card_congr eN.toEquiv).trans hN
    let ψ : G₁ →* G₂ ⧸ N := (QuotientGroup.mk' N).comp e.toMonoidHom
    have hψ_surj : Function.Surjective ψ :=
      (QuotientGroup.mk'_surjective N).comp e.surjective
    have hψ_ker : ψ.ker = N₁ := by
      ext x; simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.mem_comap, N₁, ψ]
      exact QuotientGroup.eq_one_iff (e x)
    let eQ : (G₁ ⧸ N₁) ≃* (G₂ ⧸ N) :=
      (QuotientGroup.quotientMulEquivOfEq hψ_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj)
    exact IsSupersolvable.step G₁ N₁ q hq hcardN₁ (ih eQ)

/-- Every quotient of a finite supersolvable group is supersolvable. -/
theorem isSupersolvable_quotient.{u} {G : Type u} [Group G] [Finite G]
    (hs : IsSupersolvable G) (K : Subgroup G) [K.Normal] : IsSupersolvable (G ⧸ K) := by
  classical
  induction hs with
  | one G h1 =>
    refine IsSupersolvable.one (G ⧸ K) ?_
    have hdvd : Nat.card (G ⧸ K) ∣ Nat.card G := by
      rw [← Subgroup.index_eq_card]; exact ⟨Nat.card K, (Subgroup.index_mul_card K).symm⟩
    rw [h1] at hdvd
    exact Nat.eq_one_of_dvd_one hdvd
  | step G N q hq hN hsQN ih =>
    haveI : Fintype G := Fintype.ofFinite G
    by_cases hNK : N ≤ K
    · let Kbar : Subgroup (G ⧸ N) := K.map (QuotientGroup.mk' N)
      haveI : Kbar.Normal := normal_map_of_surjective K (QuotientGroup.mk'_surjective N)
      let ψ : G ⧸ N →* G ⧸ K := QuotientGroup.lift N (QuotientGroup.mk' K) (fun x hx =>
        (QuotientGroup.eq_one_iff x).mpr (hNK hx))
      have hψ_surj : Function.Surjective ψ := by
        intro y
        rcases QuotientGroup.mk'_surjective K y with ⟨g, rfl⟩
        exact ⟨QuotientGroup.mk' N g, rfl⟩
      have hψ_ker : ψ.ker = Kbar := by
        ext z
        rcases QuotientGroup.mk'_surjective N z with ⟨g, rfl⟩
        simp only [MonoidHom.mem_ker, Kbar, Subgroup.mem_map]
        change (g : G ⧸ K) = 1 ↔ ∃ a ∈ K, QuotientGroup.mk' N a = QuotientGroup.mk' N g
        rw [QuotientGroup.eq_one_iff]
        constructor
        · intro hg; exact ⟨g, hg, rfl⟩
        · rintro ⟨a, ha, hag⟩
          have hmemN : a⁻¹ * g ∈ N := (QuotientGroup.eq_one_iff _).mp (by
            change QuotientGroup.mk' N (a⁻¹ * g) = 1
            rw [map_mul, map_inv, hag, inv_mul_cancel])
          have hmul : a * (a⁻¹ * g) ∈ K := K.mul_mem ha (hNK hmemN)
          simpa using hmul
      let eQ : (G ⧸ K) ≃* ((G ⧸ N) ⧸ Kbar) :=
        ((QuotientGroup.quotientMulEquivOfEq hψ_ker.symm).trans
          (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj)).symm
      exact isSupersolvable_of_mulEquiv eQ (ih Kbar)
    · let Nbar : Subgroup (G ⧸ K) := N.map (QuotientGroup.mk' K)
      haveI : Nbar.Normal := normal_map_of_surjective N (QuotientGroup.mk'_surjective K)
      have hcardNbar : Nat.card Nbar = q := by
        have hfac := card_eq_card_map_mul_card_subgroupOf K N
        have hinter_dvd : Nat.card (N.subgroupOf K) ∣ q := by
          rw [← hN]; exact ⟨Nat.card Nbar, by rw [hfac, mul_comm]⟩
        rcases (Nat.dvd_prime hq).mp hinter_dvd with h1 | hq'
        · rw [h1, mul_one] at hfac; rw [← hfac, hN]
        · exfalso; apply hNK
          have heq : Nat.card (N.subgroupOf K) = Nat.card N := by rw [hq', hN]
          have hle_sub : (N.subgroupOf K).map K.subtype ≤ N := by
            rintro x ⟨y, hy, rfl⟩; exact hy
          have hcard_map : Nat.card ((N.subgroupOf K).map K.subtype) = Nat.card (N.subgroupOf K) :=
            Nat.card_congr (Equiv.ofBijective
              (fun y : N.subgroupOf K => (⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩ : (N.subgroupOf K).map K.subtype))
              ⟨fun a b h => Subtype.ext (Subtype.ext (by simpa using h)),
               fun ⟨_, y, hy, rfl⟩ => ⟨⟨y, hy⟩, rfl⟩⟩).symm
          have hsub : (N.subgroupOf K).map K.subtype = N :=
            Subgroup.eq_of_le_of_card_ge hle_sub (by omega)
          intro x hx
          rw [← hsub] at hx
          rcases hx with ⟨y, _, rfl⟩; exact y.2
      let Kbar : Subgroup (G ⧸ N) := K.map (QuotientGroup.mk' N)
      haveI : Kbar.Normal := normal_map_of_surjective K (QuotientGroup.mk'_surjective N)
      let φ₁ : G →* (G ⧸ K) ⧸ Nbar := (QuotientGroup.mk' Nbar).comp (QuotientGroup.mk' K)
      let φ₂ : G →* (G ⧸ N) ⧸ Kbar := (QuotientGroup.mk' Kbar).comp (QuotientGroup.mk' N)
      have hker_eq : φ₁.ker = φ₂.ker := by
        ext g
        simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, φ₁, φ₂]
        change (QuotientGroup.mk' K g : (G ⧸ K) ⧸ Nbar) = 1 ↔
          (QuotientGroup.mk' N g : (G ⧸ N) ⧸ Kbar) = 1
        rw [QuotientGroup.eq_one_iff, QuotientGroup.eq_one_iff]
        simp only [Nbar, Kbar, Subgroup.mem_map]
        constructor
        · rintro ⟨n, hn, hng⟩
          have hdiff : n⁻¹ * g ∈ K := (QuotientGroup.eq_one_iff _).mp (by
            change QuotientGroup.mk' K (n⁻¹ * g) = 1
            rw [map_mul, map_inv, hng, inv_mul_cancel])
          refine ⟨n⁻¹ * g, hdiff, ?_⟩
          have h1 : QuotientGroup.mk' N n = 1 := (QuotientGroup.eq_one_iff n).mpr hn
          rw [map_mul, map_inv, h1, inv_one, one_mul]
        · rintro ⟨k, hk, hkg⟩
          have hdiff : k⁻¹ * g ∈ N := (QuotientGroup.eq_one_iff _).mp (by
            change QuotientGroup.mk' N (k⁻¹ * g) = 1
            rw [map_mul, map_inv, hkg, inv_mul_cancel])
          refine ⟨k⁻¹ * g, hdiff, ?_⟩
          have h1 : QuotientGroup.mk' K k = 1 := (QuotientGroup.eq_one_iff k).mpr hk
          rw [map_mul, map_inv, h1, inv_one, one_mul]
      have hsurj₁ : Function.Surjective φ₁ :=
        (QuotientGroup.mk'_surjective Nbar).comp (QuotientGroup.mk'_surjective K)
      have hsurj₂ : Function.Surjective φ₂ :=
        (QuotientGroup.mk'_surjective Kbar).comp (QuotientGroup.mk'_surjective N)
      let eQ : ((G ⧸ K) ⧸ Nbar) ≃* ((G ⧸ N) ⧸ Kbar) :=
        (QuotientGroup.quotientKerEquivOfSurjective φ₁ hsurj₁).symm.trans
          ((QuotientGroup.quotientMulEquivOfEq hker_eq).trans
            (QuotientGroup.quotientKerEquivOfSurjective φ₂ hsurj₂))
      exact IsSupersolvable.step (G ⧸ K) Nbar q hq hcardNbar (isSupersolvable_of_mulEquiv eQ (ih Kbar))

/-- Every subgroup of a finite supersolvable group is supersolvable. -/
theorem isSupersolvable_subgroup.{u} {G : Type u} [Group G] [Finite G]
    (hs : IsSupersolvable G) (H : Subgroup G) : IsSupersolvable H := by
  classical
  induction hs with
  | one G h1 =>
    refine IsSupersolvable.one H ?_
    have hdvd := Subgroup.card_subgroup_dvd_card H
    rw [h1] at hdvd
    exact Nat.eq_one_of_dvd_one hdvd
  | step G N q hq hN hsQN ih =>
    let HN : Subgroup H := N.subgroupOf H
    haveI : HN.Normal := normal_subgroupOf N H
    have hdvd : Nat.card HN ∣ q := by
      rw [← hN]
      have hle : (HN.map H.subtype) ≤ N := by rintro x ⟨y, hy, rfl⟩; exact hy
      have hcard_map : Nat.card (HN.map H.subtype) = Nat.card HN :=
        Nat.card_congr (Equiv.ofBijective (fun x : HN => (⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩ : HN.map H.subtype))
          ⟨fun a b h => Subtype.ext (Subtype.ext (by simpa using h)),
           fun ⟨_, y, hy, rfl⟩ => ⟨⟨y, hy⟩, rfl⟩⟩).symm
      rw [← hcard_map]
      have hdvd' : Nat.card ((HN.map H.subtype).subgroupOf N) ∣ Nat.card N :=
        Subgroup.card_subgroup_dvd_card _
      have heq_sub : Nat.card ((HN.map H.subtype).subgroupOf N) = Nat.card (HN.map H.subtype) :=
        Nat.card_congr
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun y => ⟨⟨y.1, hle y.2⟩, y.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rwa [heq_sub] at hdvd'
    let ψ : H →* H.map (QuotientGroup.mk' N) :=
      { toFun := fun x => ⟨QuotientGroup.mk' N x.1, ⟨x.1, x.2, rfl⟩⟩
        map_one' := by ext; simp
        map_mul' := fun x y => by ext; simp }
    have hψ_surj : Function.Surjective ψ := by
      rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
    have hψ_ker : ψ.ker = HN := by
      ext ⟨x, hx⟩
      simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, HN, ψ, Subtype.ext_iff,
        OneMemClass.coe_one]
      exact QuotientGroup.eq_one_iff x
    let eQ : (H ⧸ HN) ≃* H.map (QuotientGroup.mk' N) :=
      (QuotientGroup.quotientMulEquivOfEq hψ_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj)
    rcases (Nat.dvd_prime hq).mp hdvd with h1 | hq'
    · haveI : Fintype HN := Fintype.ofFinite HN
      have hbot : HN = ⊥ := by
        rw [Subgroup.eq_bot_iff_forall]
        intro x hx
        haveI : Subsingleton HN := Fintype.card_le_one_iff_subsingleton.mp (by
          rw [← Nat.card_eq_fintype_card]; omega)
        have : (⟨x, hx⟩ : HN) = 1 := Subsingleton.elim _ _
        exact congrArg Subtype.val this
      let eH : H ≃* H.map (QuotientGroup.mk' N) :=
        (QuotientGroup.quotientBot.symm).trans
          ((QuotientGroup.quotientMulEquivOfEq hbot.symm).trans eQ)
      exact isSupersolvable_of_mulEquiv eH (ih (H.map (QuotientGroup.mk' N)))
    · exact IsSupersolvable.step H HN q hq hq' (isSupersolvable_of_mulEquiv eQ (ih (H.map (QuotientGroup.mk' N))))

/-- Key 5-line Sylow centrality lemma: if `N ◁ K` has prime order `q` and `|K ⧸ N| = p^e`
with `p` prime and `q < p`, then `K` has a unique (hence characteristic/normal) Sylow
`p`-subgroup `P` of order `p^e`. -/
theorem exists_unique_sylow_of_prime_normal_lt.{u}
    {K : Type u} [Group K] [Finite K] (N : Subgroup K) [N.Normal]
    (q p e : ℕ) (hq : q.Prime) (hp : p.Prime) (hqlt : q < p)
    (hN : Nat.card N = q) (hKN : Nat.card (K ⧸ N) = p ^ e) :
    ∃ P : Subgroup K, P.Normal ∧ Nat.card P = p ^ e ∧
      ∀ Q : Subgroup K, Nat.card Q = p ^ e → Q = P := by
  classical
  haveI : Fintype K := Fintype.ofFinite K
  haveI : Fintype N := Fintype.ofFinite N
  haveI : Fintype (K ⧸ N) := Fintype.ofFinite (K ⧸ N)
  have hKcard : Nat.card K = p ^ e * q := by
    have := Subgroup.card_mul_index N
    rw [Subgroup.index_eq_card, hKN, hN] at this; linarith
  haveI : Fact q.Prime := ⟨hq⟩
  have hN_cyc : IsCyclic N := isCyclic_of_prime_card hN
  have hN_comm : ∀ a b : N, a * b = b * a := fun a b => by
    obtain ⟨g, hg⟩ := hN_cyc.exists_generator
    rcases hg a with ⟨m, rfl⟩
    rcases hg b with ⟨n, rfl⟩
    rw [← zpow_add, ← zpow_add, add_comm]
  have hN_central : ∀ x ∈ N, ∀ k : K, k * x * k⁻¹ = x := by
    intro x hx
    let C : Subgroup K := Subgroup.centralizer {x}
    haveI : Fintype (K ⧸ C) := Fintype.ofFinite (K ⧸ C)
    have hN_le_C : N ≤ C := by
      intro y hy
      rw [Subgroup.mem_centralizer_iff]
      intro z hz
      rw [Set.mem_singleton_iff] at hz; subst z
      have hcomm := hN_comm ⟨x, hx⟩ ⟨y, hy⟩
      exact congrArg Subtype.val hcomm
    have hidx_dvd : C.index ∣ p ^ e := by
      have h1 := Subgroup.index_mul_card C
      have h2 := Subgroup.index_mul_card N
      rw [Subgroup.index_eq_card, hKN] at h2
      have hN_dvd_C : Nat.card N ∣ Nat.card C := by
        have heq : Nat.card (N.subgroupOf C) = Nat.card N := Nat.card_congr
          { toFun := fun a => ⟨a.1.1, a.2⟩
            invFun := fun b => ⟨⟨b.1, hN_le_C b.2⟩, b.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← heq]; exact Subgroup.card_subgroup_dvd_card _
      rcases hN_dvd_C with ⟨t, ht⟩
      have hmul : C.index * t * Nat.card N = p ^ e * Nat.card N := by
        calc
          C.index * t * Nat.card N = C.index * (Nat.card N * t) := by ring
          _ = C.index * Nat.card C := by rw [← ht]
          _ = Nat.card K := h1
          _ = p ^ e * Nat.card N := h2.symm
      exact ⟨t, (Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := N)) hmul).symm⟩
    by_cases hx1 : x = 1
    · intro k; subst hx1; simp
    · have hidx_le : C.index ≤ q - 1 := by
        let orb : Finset K := Finset.univ.image (fun k : K => k * x * k⁻¹)
        have horb_sub : orb ⊆ (Finset.univ.filter (· ∈ N)).erase 1 := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹N.Normal›.conj_mem x hx k⟩⟩
          intro h1
          have : k * x = k := by
            calc k * x = (k * x * k⁻¹) * k := by group
              _ = 1 * k := by rw [h1]
              _ = k := one_mul k
          exact hx1 (mul_left_cancel (a := k) (by simpa using this))
        have horb_le : orb.card ≤ q - 1 := by
          calc
            orb.card ≤ ((Finset.univ.filter (· ∈ N)).erase 1).card := Finset.card_le_card horb_sub
            _ = (Finset.univ.filter (· ∈ N)).card - 1 :=
                  Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ 1, N.one_mem⟩)
            _ = q - 1 := by rw [← hN, Nat.card_eq_fintype_card, Fintype.card_subtype]
        have hC_le_orb : C.index ≤ orb.card := by
          rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
          let f : (K ⧸ C) → K := fun z =>
            let k := Quotient.out z
            k * x * k⁻¹
          have hf_mem : ∀ z : K ⧸ C, f z ∈ orb := fun z =>
            Finset.mem_image.mpr ⟨Quotient.out z, Finset.mem_univ _, rfl⟩
          have hf_inj : Function.Injective f := by
            intro z₁ z₂ heq
            let k₁ := Quotient.out z₁
            let k₂ := Quotient.out z₂
            have hmemC : k₂⁻¹ * k₁ ∈ C := by
              rw [Subgroup.mem_centralizer_iff]
              intro z hz; rw [Set.mem_singleton_iff] at hz; subst z
              have hconj : k₁ * x * k₁⁻¹ = k₂ * x * k₂⁻¹ := heq
              calc
                x * (k₂⁻¹ * k₁) = k₂⁻¹ * (k₂ * x * k₂⁻¹) * k₁ := by group
                _ = k₂⁻¹ * (k₁ * x * k₁⁻¹) * k₁ := by rw [← hconj]
                _ = (k₂⁻¹ * k₁) * x := by group
            have hqeq : (k₁ : K ⧸ C) = (k₂ : K ⧸ C) :=
              QuotientGroup.eq.mpr (by
                have := C.inv_mem hmemC
                simpa [mul_inv_rev] using this)
            rw [← Quotient.out_eq z₁, ← Quotient.out_eq z₂]
            exact hqeq
          calc
            Fintype.card (K ⧸ C) = (Finset.univ.image f).card :=
              (Finset.card_image_of_injective Finset.univ hf_inj).symm
            _ ≤ orb.card := Finset.card_le_card (fun y hy => by
              rcases Finset.mem_image.mp hy with ⟨z, _, rfl⟩; exact hf_mem z)
        exact le_trans hC_le_orb horb_le
      rcases (Nat.dvd_prime_pow hp).mp hidx_dvd with ⟨a, _, ha⟩
      have ha0 : a = 0 := by
        by_contra hne
        have : p ≤ p ^ a := le_self_pow₀ (le_of_lt hp.one_lt) hne
        omega
      have hC_top : C = ⊤ := Subgroup.index_eq_one.mp (by rw [ha, ha0, pow_zero])
      intro k
      have hkC : k ∈ C := by rw [hC_top]; trivial
      have hcomm := Subgroup.mem_centralizer_iff.mp hkC x (Set.mem_singleton x)
      calc k * x * k⁻¹ = (x * k) * k⁻¹ := by rw [hcomm]
        _ = x := by group
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p K))
  have hPcard : Nat.card (P : Subgroup K) = p ^ e := by
    have h1 := P.card_eq_multiplicity
    rw [hKcard, Nat.factorization_mul (pow_ne_zero e hp.ne_zero) hq.ne_zero, Finsupp.add_apply,
        hp.factorization_pow, Finsupp.single_eq_same, hq.factorization,
        Finsupp.single_eq_of_ne (ne_of_lt hqlt).symm, add_zero] at h1
    exact h1
  have hP_norm : (P : Subgroup K).Normal := by
    constructor
    intro g hg k
    have hNP_card : (Finset.univ.filter (fun x : K => ∃ n ∈ N, ∃ h ∈ (P : Subgroup K), n * h = x)).card =
        Nat.card K := by
      let f : N × (P : Subgroup K) → K := fun p => p.1.1 * p.2.1
      have hfinj : Function.Injective f := by
        rintro ⟨⟨n₁, hn₁⟩, ⟨h₁, hh₁⟩⟩ ⟨⟨n₂, hn₂⟩, ⟨h₂, hh₂⟩⟩ heq
        change n₁ * h₁ = n₂ * h₂ at heq
        have hmem : n₂⁻¹ * n₁ = h₂ * h₁⁻¹ := by
          calc n₂⁻¹ * n₁ = n₂⁻¹ * (n₁ * h₁) * h₁⁻¹ := by group
            _ = n₂⁻¹ * (n₂ * h₂) * h₁⁻¹ := by rw [heq]
            _ = h₂ * h₁⁻¹ := by group
        have hinN : h₂ * h₁⁻¹ ∈ N := hmem ▸ N.mul_mem (N.inv_mem hn₂) hn₁
        have hinP : h₂ * h₁⁻¹ ∈ (P : Subgroup K) := (P : Subgroup K).mul_mem hh₂ ((P : Subgroup K).inv_mem hh₁)
        have hord1 : orderOf (h₂ * h₁⁻¹) ∣ q := by rw [← hN]; exact orderOf_dvd_card_of_mem hinN
        have hord2 : orderOf (h₂ * h₁⁻¹) ∣ p ^ e := by rw [← hPcard]; exact orderOf_dvd_card_of_mem hinP
        have hcop : Nat.Coprime q (p ^ e) := (hq.coprime_iff_not_dvd.mpr (by
          intro h; exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp).mp h) (ne_of_lt hqlt))).pow_right e
        have hord_one : orderOf (h₂ * h₁⁻¹) = 1 :=
          Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hord1 hord2)
        have heq1 : h₂ * h₁⁻¹ = 1 := orderOf_eq_one_iff.mp hord_one
        have hh_eq : h₁ = h₂ := by
          calc h₁ = 1 * h₁ := (one_mul _).symm
            _ = (h₂ * h₁⁻¹) * h₁ := by rw [heq1]
            _ = h₂ := by group
        have hn_eq : n₁ = n₂ := mul_right_cancel (hh_eq ▸ heq)
        ext <;> assumption
      have himg : Finset.univ.image f =
          Finset.univ.filter (fun x : K => ∃ n ∈ N, ∃ h ∈ (P : Subgroup K), n * h = x) := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, Prod.exists, Subtype.exists, f]
        exact ⟨fun ⟨a, ha, b, hb, h⟩ => ⟨a, ha, b, hb, h⟩, fun ⟨a, ha, b, hb, h⟩ => ⟨a, ha, b, hb, h⟩⟩
      rw [← himg, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_prod,
          ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hN, hPcard, hKcard, mul_comm]
    have hk_mem : k ∈ Finset.univ.filter (fun x : K => ∃ n ∈ N, ∃ h ∈ (P : Subgroup K), n * h = x) := by
      have heq_univ : Finset.univ.filter (fun x : K => ∃ n ∈ N, ∃ h ∈ (P : Subgroup K), n * h = x) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [hNP_card, Nat.card_eq_fintype_card])
      rw [heq_univ]; exact Finset.mem_univ k
    rcases (Finset.mem_filter.mp hk_mem).2 with ⟨n, hn, h, hh, rfl⟩
    have hcomm : (h * g * h⁻¹) * n = n * (h * g * h⁻¹) := by
      have hc := hN_central n hn (h * g * h⁻¹)
      calc (h * g * h⁻¹) * n = ((h * g * h⁻¹) * n * (h * g * h⁻¹)⁻¹) * (h * g * h⁻¹) := by group
        _ = n * (h * g * h⁻¹) := by rw [hc]
    have hres : (n * h) * g * (n * h)⁻¹ = h * g * h⁻¹ := by
      calc (n * h) * g * (n * h)⁻¹ = n * (h * g * h⁻¹) * n⁻¹ := by group
        _ = (h * g * h⁻¹) * n * n⁻¹ := by rw [← hcomm]
        _ = h * g * h⁻¹ := by group
    rw [hres]
    exact (P : Subgroup K).mul_mem ((P : Subgroup K).mul_mem hh hg) ((P : Subgroup K).inv_mem hh)
  refine ⟨P, hP_norm, hPcard, ?_⟩
  intro Q hQcard
  have hQ_le : Q ≤ P := by
    intro x hx
    have hordQ : orderOf x ∣ p ^ e := by rw [← hQcard]; exact orderOf_dvd_card_of_mem hx
    have hordbar : orderOf (QuotientGroup.mk' (P : Subgroup K) x) ∣ q := by
      have hcardKP : Nat.card (K ⧸ (P : Subgroup K)) = q := by
        have := Subgroup.card_mul_index (P : Subgroup K)
        rw [Subgroup.index_eq_card, hPcard, hKcard] at this
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos e) (by linarith)
      rw [← hcardKP]; exact orderOf_dvd_natCard _
    have hord_dvd : orderOf (QuotientGroup.mk' (P : Subgroup K) x) ∣ p ^ e :=
      dvd_trans (orderOf_map_dvd _ x) hordQ
    have hcop : Nat.Coprime (p ^ e) q := (hp.coprime_iff_not_dvd.mpr (by
      intro h; exact absurd ((Nat.prime_dvd_prime_iff_eq hp hq).mp h) (ne_of_gt hqlt))).pow_left e
    have h1 : QuotientGroup.mk' (P : Subgroup K) x = 1 :=
      orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hord_dvd hordbar))
    exact (QuotientGroup.eq_one_iff x).mp h1
  exact Subgroup.eq_of_le_of_card_ge hQ_le (by rw [hQcard, hPcard])

/-- Helper: maximal prime factor of any `n > 1`. -/
theorem exists_max_primeFactor {n : ℕ} (hn : 1 < n) :
    ∃ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, q ≤ p := by
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hn
  exact Finset.exists_max_image n.primeFactors id hne

/-- **Every finite supersolvable group admits a normal Sylow tower of supersolvable type.** -/
theorem isSupersolvable_hasSupersolvableTower.{u} :
    ∀ (n : ℕ) (G : Type u) [Group G] [Finite G],
      Nat.card G = n → IsSupersolvable G → HasSupersolvableTower G := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ hcard hs
    haveI : Fintype G := Fintype.ofFinite G
    by_cases hn1 : n ≤ 1
    · have h1 : Nat.card G = 1 := by have hpos : 0 < Nat.card G := Nat.card_pos; omega
      exact HasSupersolvableTower.one G h1
    · have hgt1 : 1 < Nat.card G := by omega
      cases hs with
      | one _ h1 => omega
      | step _ N q hq hN hsQN =>
        obtain ⟨p, hp_mem, hp_max⟩ := exists_max_primeFactor hgt1
        have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
        have hp_dvd : p ∣ Nat.card G := Nat.dvd_of_mem_primeFactors hp_mem
        have hGmul : Nat.card (G ⧸ N) * q = Nat.card G := by
          have := Subgroup.card_mul_index N
          rw [Subgroup.index_eq_card, hN] at this; linarith
        have hQlt_card : Nat.card (G ⧸ N) < n := by
          have hpos : 0 < Nat.card (G ⧸ N) := Nat.card_pos
          have hq2 : 2 ≤ q := hq.two_le
          nlinarith
        have htQ : HasSupersolvableTower (G ⧸ N) := ih (Nat.card (G ⧸ N)) hQlt_card (G ⧸ N) rfl hsQN
        have hq_le_p : q ≤ p := hp_max q (Nat.mem_primeFactors.mpr ⟨hq, by rw [← hGmul]; exact dvd_mul_left q _, by omega⟩)
        by_cases hqp : q = p
        · have hN_p : Nat.card N = p := hN.trans hqp
          by_cases hpQ : p ∣ Nat.card (G ⧸ N)
          · cases htQ with
            | one _ h1 => rw [h1] at hpQ; exact absurd (Nat.eq_one_of_dvd_one hpQ) hp.ne_one
            | step _ Pbar p' e' hp' he' hPbar hQbar_lt htQbar =>
              have hp'_eq : p' = p := by
                have hp'_dvd_Q : p' ∣ Nat.card (G ⧸ N) := by
                  have hsub := Subgroup.card_subgroup_dvd_card Pbar
                  rw [hPbar] at hsub
                  exact dvd_trans (dvd_pow_self p' (ne_of_gt he')) hsub
                have h1 : p' ≤ p := hp_max p' (Nat.mem_primeFactors.mpr
                  ⟨hp', dvd_trans hp'_dvd_Q (by rw [← hGmul]; exact dvd_mul_right _ _), by omega⟩)
                by_contra hne
                have hlt : p' < p := by omega
                have hpmem : p ∈ (Nat.card ((G ⧸ N) ⧸ Pbar)).primeFactors := by
                  refine Nat.mem_primeFactors.mpr ⟨hp, ?_, ne_of_gt (Nat.card_pos (α := (G ⧸ N) ⧸ Pbar))⟩
                  have hmul : Nat.card ((G ⧸ N) ⧸ Pbar) * p' ^ e' = Nat.card (G ⧸ N) := by
                    have := Subgroup.card_mul_index Pbar
                    rw [Subgroup.index_eq_card, hPbar] at this; linarith
                  rw [← hmul] at hpQ
                  rcases hp.dvd_mul.mp hpQ with hd | hd
                  · exact hd
                  · exact absurd ((Nat.prime_dvd_prime_iff_eq hp hp').mp (hp.dvd_of_dvd_pow hd)) (ne_of_gt hlt)
                exact not_lt_of_gt hlt (hQbar_lt p hpmem)
              subst p'
              let P : Subgroup G := Pbar.comap (QuotientGroup.mk' N)
              haveI : P.Normal := Subgroup.Normal.comap ‹Pbar.Normal› (QuotientGroup.mk' N)
              have hP_card : Nat.card P = p ^ (e' + 1) := by
                have hN_le_P : N ≤ P := fun x hx => by
                  show (x : G ⧸ N) ∈ Pbar
                  rw [(QuotientGroup.eq_one_iff x).mpr hx]; exact Pbar.one_mem
                have hfac := card_eq_card_map_mul_card_subgroupOf N P
                have hmap : P.map (QuotientGroup.mk' N) = Pbar :=
                  Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N) Pbar
                have hinter : Nat.card (P.subgroupOf N) = p := by
                  have htop : P.subgroupOf N = ⊤ := by ext x; simp [Subgroup.mem_subgroupOf, hN_le_P x.2]
                  rw [htop, Subgroup.card_top, hN_p]
                rw [hmap, hPbar, hinter] at hfac
                rw [hfac, pow_succ]
              let φ : G →* (G ⧸ N) ⧸ Pbar := (QuotientGroup.mk' Pbar).comp (QuotientGroup.mk' N)
              have hφ_surj : Function.Surjective φ :=
                (QuotientGroup.mk'_surjective Pbar).comp (QuotientGroup.mk'_surjective N)
              have hφ_ker : φ.ker = P := by
                ext x; simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.mem_comap, P, φ]
                exact QuotientGroup.eq_one_iff _
              let eQ : (G ⧸ P) ≃* ((G ⧸ N) ⧸ Pbar) :=
                (QuotientGroup.quotientMulEquivOfEq hφ_ker.symm).trans
                  (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj)
              have hcard_eq : Nat.card (G ⧸ P) = Nat.card ((G ⧸ N) ⧸ Pbar) := Nat.card_congr eQ.toEquiv
              have hGP_lt_n : Nat.card (G ⧸ P) < n := by
                have h1 : Nat.card (G ⧸ P) * Nat.card P = Nat.card G := by
                  rw [← Subgroup.index_eq_card, mul_comm]; exact Subgroup.card_mul_index P
                have hpos : 0 < Nat.card (G ⧸ P) := Nat.card_pos
                have hP2 : 2 ≤ Nat.card P := by
                  rw [hP_card]; exact le_trans hp.two_le (le_self_pow₀ (le_of_lt hp.one_lt) (by omega))
                nlinarith
              refine HasSupersolvableTower.step G P p (e' + 1) hp (by omega) hP_card
                (by rwa [hcard_eq]) ?_
              exact ih (Nat.card (G ⧸ P)) hGP_lt_n (G ⧸ P) rfl
                (isSupersolvable_quotient (IsSupersolvable.step G N p hp hN_p hsQN) P)
          · refine HasSupersolvableTower.step G N p 1 hp (by omega) (by rw [hN_p, pow_one]) ?_ htQ
            intro r hr
            have hr_le : r ≤ p := hp_max r (Nat.mem_primeFactors.mpr
              ⟨Nat.prime_of_mem_primeFactors hr,
               dvd_trans (Nat.dvd_of_mem_primeFactors hr) (by rw [← hGmul]; exact dvd_mul_right _ _),
               by omega⟩)
            have hr_ne : r ≠ p := fun heq => hpQ (heq ▸ Nat.dvd_of_mem_primeFactors hr)
            omega
        · have hqlt : q < p := by omega
          have hpQ : p ∣ Nat.card (G ⧸ N) := by
            rw [← hGmul] at hp_dvd
            rcases hp.dvd_mul.mp hp_dvd with hd | hd
            · exact hd
            · exact absurd ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd) (ne_of_gt hqlt)
          cases htQ with
          | one _ h1 => rw [h1] at hpQ; exact absurd (Nat.eq_one_of_dvd_one hpQ) hp.ne_one
          | step _ Pbar p' e' hp' he' hPbar hQbar_lt _ =>
            have hp'_eq : p' = p := by
              have hp'_dvd_Q : p' ∣ Nat.card (G ⧸ N) := by
                have hsub := Subgroup.card_subgroup_dvd_card Pbar
                rw [hPbar] at hsub
                exact dvd_trans (dvd_pow_self p' (ne_of_gt he')) hsub
              have h1 : p' ≤ p := hp_max p' (Nat.mem_primeFactors.mpr
                ⟨hp', dvd_trans hp'_dvd_Q (by rw [← hGmul]; exact dvd_mul_right _ _), by omega⟩)
              by_contra hne
              have hlt : p' < p := by omega
              have hpmem : p ∈ (Nat.card ((G ⧸ N) ⧸ Pbar)).primeFactors := by
                refine Nat.mem_primeFactors.mpr ⟨hp, ?_, ne_of_gt (Nat.card_pos (α := (G ⧸ N) ⧸ Pbar))⟩
                have hmul : Nat.card ((G ⧸ N) ⧸ Pbar) * p' ^ e' = Nat.card (G ⧸ N) := by
                  have := Subgroup.card_mul_index Pbar
                  rw [Subgroup.index_eq_card, hPbar] at this; linarith
                rw [← hmul] at hpQ
                rcases hp.dvd_mul.mp hpQ with hd | hd
                · exact hd
                · exact absurd ((Nat.prime_dvd_prime_iff_eq hp hp').mp (hp.dvd_of_dvd_pow hd)) (ne_of_gt hlt)
              exact not_lt_of_gt hlt (hQbar_lt p hpmem)
            subst p'
            let K : Subgroup G := Pbar.comap (QuotientGroup.mk' N)
            haveI : K.Normal := Subgroup.Normal.comap ‹Pbar.Normal› (QuotientGroup.mk' N)
            have hN_le_K : N ≤ K := fun x hx => by
              show (x : G ⧸ N) ∈ Pbar
              rw [(QuotientGroup.eq_one_iff x).mpr hx]; exact Pbar.one_mem
            let NK : Subgroup K := N.subgroupOf K
            haveI : NK.Normal := normal_subgroupOf N K
            have hcardNK : Nat.card NK = q := by
              have heq : Nat.card NK = Nat.card N := Nat.card_congr
                { toFun := fun x => ⟨x.1.1, x.2⟩
                  invFun := fun y => ⟨⟨y.1, hN_le_K y.2⟩, y.2⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
              rw [heq, hN]
            have hcardKNK : Nat.card (K ⧸ NK) = p ^ e' := by
              have hfac := card_eq_card_map_mul_card_subgroupOf N K
              have hmap : K.map (QuotientGroup.mk' N) = Pbar :=
                Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N) Pbar
              have hinter : Nat.card (K.subgroupOf N) = q := by
                have htop : K.subgroupOf N = ⊤ := by ext x; simp [Subgroup.mem_subgroupOf, hN_le_K x.2]
                rw [htop, Subgroup.card_top, hN]
              rw [hmap, hPbar, hinter] at hfac
              have hmul : Nat.card (K ⧸ NK) * q = p ^ e' * q := by
                have := Subgroup.card_mul_index NK
                rw [Subgroup.index_eq_card, hcardNK, hfac] at this; linarith
              exact Nat.eq_of_mul_eq_mul_right hq.pos hmul
            obtain ⟨PK, _, hPK_card, hPK_uniq⟩ :=
              exists_unique_sylow_of_prime_normal_lt NK q p e' hq hp hqlt hcardNK hcardKNK
            let P : Subgroup G := PK.map K.subtype
            have hP_card : Nat.card P = p ^ e' := by
              have heq : Nat.card P = Nat.card PK := Nat.card_congr
                (Equiv.ofBijective (fun x : PK => (⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩ : P))
                  ⟨fun a b h => Subtype.ext (Subtype.ext (by simpa using h)),
                   fun ⟨_, y, hy, rfl⟩ => ⟨⟨y, hy⟩, rfl⟩⟩).symm
              rw [heq, hPK_card]
            haveI : P.Normal := by
              constructor
              intro x hx g
              let QK : Subgroup K :=
                { carrier := {y : K | g⁻¹ * y.1 * g ∈ P}
                  mul_mem' := fun {a b} ha hb => by
                    show g⁻¹ * (a.1 * b.1) * g ∈ P
                    have h1 : g⁻¹ * (a.1 * b.1) * g = (g⁻¹ * a.1 * g) * (g⁻¹ * b.1 * g) := by group
                    rw [h1]; exact P.mul_mem ha hb
                  one_mem' := by show g⁻¹ * 1 * g ∈ P; simp [P.one_mem]
                  inv_mem' := fun {a} ha => by
                    show g⁻¹ * a.1⁻¹ * g ∈ P
                    have h1 : g⁻¹ * a.1⁻¹ * g = (g⁻¹ * a.1 * g)⁻¹ := by group
                    rw [h1]; exact P.inv_mem ha }
              have hQK_card : Nat.card QK = p ^ e' := by
                rw [← hP_card]
                refine Nat.card_congr
                  { toFun := fun y => ⟨g⁻¹ * y.1.1 * g, y.2⟩
                    invFun := fun z => ⟨⟨g * z.1 * g⁻¹, by
                      have hzK : z.1 ∈ K := by rcases z.2 with ⟨w, _, hw⟩; exact hw ▸ w.2
                      exact ‹K.Normal›.conj_mem z.1 hzK g⟩, by
                      show g⁻¹ * (g * z.1 * g⁻¹) * g ∈ P
                      simp [mul_assoc, z.2]⟩
                    left_inv := fun y => by ext; simp [mul_assoc]
                    right_inv := fun z => by ext; simp [mul_assoc] }
              have hQK_eq : QK = PK := hPK_uniq QK hQK_card
              have hxK : x ∈ K := by rcases hx with ⟨w, _, rfl⟩; exact w.2
              have hgxK : g * x * g⁻¹ ∈ K := ‹K.Normal›.conj_mem x hxK g
              have hmemQK : (⟨g * x * g⁻¹, hgxK⟩ : K) ∈ QK := by
                show g⁻¹ * (g * x * g⁻¹) * g ∈ P
                simpa [mul_assoc] using hx
              rw [hQK_eq] at hmemQK
              exact ⟨⟨g * x * g⁻¹, hgxK⟩, hmemQK, rfl⟩
            have hGP_lt : ∀ r ∈ (Nat.card (G ⧸ P)).primeFactors, r < p := by
              intro r hr
              have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr
              have hr_dvd_GP : r ∣ Nat.card (G ⧸ P) := Nat.dvd_of_mem_primeFactors hr
              have hGP_mul : Nat.card (G ⧸ P) * p ^ e' = Nat.card G := by
                have := Subgroup.card_mul_index P
                rw [Subgroup.index_eq_card, hP_card] at this; linarith
              have hr_le : r ≤ p := hp_max r (Nat.mem_primeFactors.mpr
                ⟨hr_p, dvd_trans hr_dvd_GP (by rw [← hGP_mul]; exact dvd_mul_right _ _), by omega⟩)
              have hr_ne : r ≠ p := by
                intro heq; subst r
                have hQmul : Nat.card ((G ⧸ N) ⧸ Pbar) * p ^ e' = Nat.card (G ⧸ N) := by
                  have := Subgroup.card_mul_index Pbar
                  rw [Subgroup.index_eq_card, hPbar] at this; linarith
                have heq_cards : Nat.card (G ⧸ P) = Nat.card ((G ⧸ N) ⧸ Pbar) * q := by
                  apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos e')
                  calc
                    Nat.card (G ⧸ P) * p ^ e' = Nat.card G := hGP_mul
                    _ = Nat.card (G ⧸ N) * q := hGmul.symm
                    _ = (Nat.card ((G ⧸ N) ⧸ Pbar) * p ^ e') * q := by rw [hQmul]
                    _ = (Nat.card ((G ⧸ N) ⧸ Pbar) * q) * p ^ e' := by ring
                rw [heq_cards] at hr_dvd_GP
                rcases hp.dvd_mul.mp hr_dvd_GP with h1 | h2
                · exact lt_irrefl p (hQbar_lt p (Nat.mem_primeFactors.mpr
                    ⟨hp, h1, ne_of_gt (Nat.card_pos (α := (G ⧸ N) ⧸ Pbar))⟩))
                · exact absurd ((Nat.prime_dvd_prime_iff_eq hp hq).mp h2) (ne_of_gt hqlt)
              omega
            have hGP_lt_n : Nat.card (G ⧸ P) < n := by
              have h1 : Nat.card (G ⧸ P) * Nat.card P = Nat.card G := by
                rw [← Subgroup.index_eq_card, mul_comm]; exact Subgroup.card_mul_index P
              have hpos : 0 < Nat.card (G ⧸ P) := Nat.card_pos
              have hP2 : 2 ≤ Nat.card P := by
                rw [hP_card]; exact le_trans hp.two_le (le_self_pow₀ (le_of_lt hp.one_lt) (ne_of_gt he'))
              nlinarith
            refine HasSupersolvableTower.step G P p e' hp he' hP_card hGP_lt ?_
            exact ih (Nat.card (G ⧸ P)) hGP_lt_n (G ⧸ P) rfl
              (isSupersolvable_quotient (IsSupersolvable.step G N q hq hN hsQN) P)

/-- **Theorem Q1 (Self-Contained Herzog–Schönheim for ALL Finite Supersolvable Groups):**
Every finite supersolvable group satisfies the Herzog–Schönheim Conjecture. -/
theorem satisfiesHS_of_isSupersolvable.{u, v}
    {G : Type u} [Group G] [Finite G] (hs : IsSupersolvable G) :
    SatisfiesHS.{u, v} G :=
  satisfiesHS_of_hasSupersolvableTower
    (isSupersolvable_hasSupersolvableTower (Nat.card G) G rfl hs)

/-- Every finite abelian group is supersolvable. -/
theorem isSupersolvable_of_commGroup.{u} :
    ∀ (n : ℕ) (G : Type u) [CommGroup G] [Finite G],
      Nat.card G = n → IsSupersolvable G := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ hcard
    haveI : Fintype G := Fintype.ofFinite G
    by_cases hn1 : n ≤ 1
    · have h1 : Nat.card G = 1 := by have := Nat.card_pos (α := G); omega
      exact IsSupersolvable.one G h1
    · obtain ⟨q, hq, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.card G ≠ 1)
      haveI : Fact q.Prime := ⟨hq⟩
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card (G := G) q
        (by rw [← Nat.card_eq_fintype_card]; exact hq_dvd)
      let N : Subgroup G := Subgroup.zpowers x
      have hN_card : Nat.card N = q := by rw [Nat.card_zpowers, hx]
      have hQ_lt : Nat.card (G ⧸ N) < n := by
        have hmul : Nat.card (G ⧸ N) * q = Nat.card G := by
          have := Subgroup.card_mul_index N; rw [Subgroup.index_eq_card, hN_card] at this; linarith
        have hpos : 0 < Nat.card (G ⧸ N) := Nat.card_pos
        have hq2 : 2 ≤ q := hq.two_le
        nlinarith
      exact IsSupersolvable.step G N q hq hN_card (ih (Nat.card (G ⧸ N)) hQ_lt (G ⧸ N) rfl)

/-- Every finite abelian group satisfies the Herzog–Schönheim Conjecture. -/
theorem satisfiesHS_of_commGroup.{u, v} (G : Type u) [CommGroup G] [Finite G] :
    SatisfiesHS.{u, v} G :=
  satisfiesHS_of_isSupersolvable (isSupersolvable_of_commGroup (Nat.card G) G rfl)

/-- Every finite cyclic-by-abelian group (`C ◁ G` cyclic, `G ⧸ C` abelian) is supersolvable. -/
theorem isSupersolvable_of_cyclic_by_abelian.{u} :
    ∀ (n : ℕ) (G : Type u) [Group G] [Finite G],
      Nat.card G = n →
      (∃ (C : Subgroup G) (_ : C.Normal), IsCyclic C ∧ ∀ a b : G ⧸ C, a * b = b * a) →
      IsSupersolvable G := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ hcard ⟨C, hC_norm, hC_cyc, hGC_comm⟩
    haveI : Fintype G := Fintype.ofFinite G
    haveI : Fintype C := Fintype.ofFinite C
    by_cases hC1 : Nat.card C ≤ 1
    · have hCbot : C = ⊥ := by
        rw [Subgroup.eq_bot_iff_forall]
        intro x hx
        haveI : Subsingleton C := Fintype.card_le_one_iff_subsingleton.mp (by
          rw [← Nat.card_eq_fintype_card]; omega)
        exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : C) 1)
      have hGcomm : ∀ a b : G, a * b = b * a := by
        intro a b
        have hq := hGC_comm (QuotientGroup.mk' C a) (QuotientGroup.mk' C b)
        rw [← map_mul, ← map_mul] at hq
        have hmem : (b * a)⁻¹ * (a * b) ∈ C := (QuotientGroup.eq_one_iff _).mp (by
          change QuotientGroup.mk' C ((b * a)⁻¹ * (a * b)) = 1
          rw [map_mul, map_inv, hq, inv_mul_cancel])
        rw [hCbot, Subgroup.mem_bot] at hmem
        calc a * b = (b * a) * ((b * a)⁻¹ * (a * b)) := by group
          _ = (b * a) * 1 := by rw [hmem]
          _ = b * a := mul_one _
      letI : CommGroup G := { ‹Group G› with mul_comm := hGcomm }
      exact isSupersolvable_of_commGroup n G hcard
    · obtain ⟨q, hq, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.card C ≠ 1)
      obtain ⟨g, hg⟩ := hC_cyc.exists_generator
      have hord_g : orderOf g = Nat.card C := by
        rw [← Nat.card_zpowers]
        have htop : Subgroup.zpowers g = ⊤ := by ext x; simp [hg x]
        rw [htop, Subgroup.card_top]
      let x : C := g ^ (Nat.card C / q)
      have hord_x : orderOf x = q := by
        rw [orderOf_pow, hord_g]
        have hmul : q * (Nat.card C / q) = Nat.card C := Nat.mul_div_cancel' hq_dvd
        have hgcd : Nat.gcd (Nat.card C) (Nat.card C / q) = Nat.card C / q :=
          Nat.gcd_eq_right ⟨q, by linarith⟩
        rw [hgcd]
        have hpos : 0 < Nat.card C / q := Nat.div_pos (Nat.le_of_dvd (by omega) hq_dvd) hq.pos
        exact Nat.div_eq_of_eq_mul_left hpos hmul.symm
      let N : Subgroup G := (Subgroup.zpowers x).map C.subtype
      have hN_card : Nat.card N = q := by
        have heq : Nat.card N = Nat.card (Subgroup.zpowers x) := Nat.card_congr
          (Equiv.ofBijective (fun y : Subgroup.zpowers x => (⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩ : N))
            ⟨fun a b h => Subtype.ext (Subtype.ext (by simpa using h)),
             fun ⟨_, y, hy, rfl⟩ => ⟨⟨y, hy⟩, rfl⟩⟩).symm
        rw [heq, Nat.card_zpowers, hord_x]
      have hN_char : ∀ y : C, y ^ q = 1 → y ∈ Subgroup.zpowers x := by
        intro y hy
        rcases hg y with ⟨k, rfl⟩
        have hzk : g ^ (k * (q : ℤ)) = 1 := by
          rw [zpow_mul, zpow_natCast]; exact hy
        have hdvd1 : (Nat.card C : ℤ) ∣ k * (q : ℤ) := by
          rw [← hord_g]
          exact orderOf_dvd_iff_zpow_eq_one.mpr hzk
        have hdiv_dvd : ((Nat.card C / q : ℕ) : ℤ) ∣ k := by
          have h2 : (Nat.card C : ℤ) = ((Nat.card C / q : ℕ) : ℤ) * (q : ℤ) := by
            exact_mod_cast (Nat.div_mul_cancel hq_dvd).symm
          rw [h2] at hdvd1
          exact (mul_dvd_mul_iff_right (by exact_mod_cast hq.ne_zero : (q : ℤ) ≠ 0)).mp hdvd1
        rcases hdiv_dvd with ⟨m, hm⟩
        refine ⟨m, ?_⟩
        change (g ^ (Nat.card C / q)) ^ m = g ^ k
        rw [← zpow_natCast, ← zpow_mul, ← hm]
      haveI : N.Normal := by
        constructor
        intro y hy a
        rcases hy with ⟨c, hc, rfl⟩
        have hc_pow : c ^ q = 1 := by
          rcases hc with ⟨m, rfl⟩
          change (x ^ m) ^ q = 1
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
              ← hord_x, pow_orderOf_eq_one, one_zpow]
        have hac_mem : a * c.1 * a⁻¹ ∈ C := hC_norm.conj_mem c.1 c.2 a
        let c' : C := ⟨a * c.1 * a⁻¹, hac_mem⟩
        have hc'_pow : c' ^ q = 1 := by
          ext
          show (a * c.1 * a⁻¹) ^ q = 1
          rw [conj_pow]
          have h1 : c.1 ^ q = 1 := congrArg Subtype.val hc_pow
          rw [h1, mul_one, mul_inv_cancel]
        exact ⟨c', hN_char c' hc'_pow, rfl⟩
      let C' : Subgroup (G ⧸ N) := C.map (QuotientGroup.mk' N)
      haveI : C'.Normal := normal_map_of_surjective C (QuotientGroup.mk'_surjective N)
      have hC'_cyc : IsCyclic C' := by
        refine ⟨⟨⟨QuotientGroup.mk' N g.1, ⟨g.1, g.2, rfl⟩⟩, ?_⟩⟩
        rintro ⟨_, c, hc, rfl⟩
        rcases hg ⟨c, hc⟩ with ⟨m, hm⟩
        refine ⟨m, ?_⟩
        ext
        have hval : g.1 ^ m = c := congrArg Subtype.val hm
        change (QuotientGroup.mk' N g.1) ^ m = QuotientGroup.mk' N c
        rw [← map_zpow, hval]
      have hQ_comm : ∀ a b : (G ⧸ N) ⧸ C', a * b = b * a := by
        intro a b
        rcases QuotientGroup.mk'_surjective C' a with ⟨x, rfl⟩
        rcases QuotientGroup.mk'_surjective C' b with ⟨y, rfl⟩
        rcases QuotientGroup.mk'_surjective N x with ⟨u, rfl⟩
        rcases QuotientGroup.mk'_surjective N y with ⟨v, rfl⟩
        have hcomm := hGC_comm (QuotientGroup.mk' C u) (QuotientGroup.mk' C v)
        rw [← map_mul, ← map_mul] at hcomm
        have hmemC : (v * u)⁻¹ * (u * v) ∈ C := (QuotientGroup.eq_one_iff _).mp (by
          change QuotientGroup.mk' C ((v * u)⁻¹ * (u * v)) = 1
          rw [map_mul, map_inv, hcomm, inv_mul_cancel])
        have hmemC' : (QuotientGroup.mk' N v * QuotientGroup.mk' N u)⁻¹ *
            (QuotientGroup.mk' N u * QuotientGroup.mk' N v) ∈ C' := by
          refine ⟨(v * u)⁻¹ * (u * v), hmemC, ?_⟩
          simp [map_mul, map_inv]
        have hqeq : QuotientGroup.mk' C' (QuotientGroup.mk' N u * QuotientGroup.mk' N v) =
            QuotientGroup.mk' C' (QuotientGroup.mk' N v * QuotientGroup.mk' N u) := by
          rw [← inv_mul_eq_one, ← map_inv, ← map_mul]
          change ((_ : G ⧸ N) : (G ⧸ N) ⧸ C') = 1
          rw [QuotientGroup.eq_one_iff]
          simpa using C'.inv_mem hmemC'
        simpa [map_mul] using hqeq
      have hQ_lt : Nat.card (G ⧸ N) < n := by
        have hmul : Nat.card (G ⧸ N) * q = Nat.card G := by
          have := Subgroup.card_mul_index N; rw [Subgroup.index_eq_card, hN_card] at this; linarith
        have hpos : 0 < Nat.card (G ⧸ N) := Nat.card_pos
        have hq2 : 2 ≤ q := hq.two_le
        nlinarith
      exact IsSupersolvable.step G N q hq hN_card
        (ih (Nat.card (G ⧸ N)) hQ_lt (G ⧸ N) rfl ⟨C', inferInstance, hC'_cyc, hQ_comm⟩)

/-- Every finite cyclic-by-abelian group satisfies the Herzog–Schönheim Conjecture. -/
theorem satisfiesHS_of_cyclic_by_abelian.{u, v}
    {G : Type u} [Group G] [Finite G]
    (C : Subgroup G) [C.Normal] (hC : IsCyclic C)
    (hQ : ∀ a b : G ⧸ C, a * b = b * a) :
    SatisfiesHS.{u, v} G :=
  satisfiesHS_of_isSupersolvable
    (isSupersolvable_of_cyclic_by_abelian (Nat.card G) G rfl ⟨C, inferInstance, hC, hQ⟩)

/-- Every finite nilpotent group is supersolvable. -/
theorem isSupersolvable_of_isNilpotent.{u} :
    ∀ (n : ℕ) (G : Type u) [Group G] [Finite G],
      Nat.card G = n → Group.IsNilpotent G → IsSupersolvable G := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ hcard hnil
    haveI : Fintype G := Fintype.ofFinite G
    haveI : Fintype (Subgroup.center G) := Fintype.ofFinite (Subgroup.center G)
    by_cases hn1 : n ≤ 1
    · have h1 : Nat.card G = 1 := by have := Nat.card_pos (α := G); omega
      exact IsSupersolvable.one G h1
    · haveI : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by
        rw [← Nat.card_eq_fintype_card]; omega)
      have hZ_nt : Subgroup.center G ≠ ⊥ := by
        intro hbot
        have hucs : ∀ k : ℕ, upperCentralSeries G k = ⊥ := by
          intro k
          induction k with
          | zero => exact upperCentralSeries_zero G
          | succ k ihk =>
            rw [Subgroup.eq_bot_iff_forall]
            intro x hx
            rw [mem_upperCentralSeries_succ_iff, ihk] at hx
            have hxZ : x ∈ Subgroup.center G := by
              rw [Subgroup.mem_center_iff]
              intro y
              have h1 := hx y
              rw [Subgroup.mem_bot] at h1
              calc y * x = (x * y * x⁻¹ * y⁻¹)⁻¹ * (x * y) := by group
                _ = 1⁻¹ * (x * y) := by rw [h1]
                _ = x * y := by group
            rw [hbot, Subgroup.mem_bot] at hxZ
            exact hxZ
        obtain ⟨k, hk⟩ := hnil.nilpotent
        have htop_bot : (⊤ : Subgroup G) = ⊥ := hk.symm.trans (hucs k)
        obtain ⟨a, b, hab⟩ := exists_pair_ne G
        have ha : a = 1 := Subgroup.mem_bot.mp (htop_bot ▸ Subgroup.mem_top a)
        have hb : b = 1 := Subgroup.mem_bot.mp (htop_bot ▸ Subgroup.mem_top b)
        exact hab (ha.trans hb.symm)
      have hZ_gt1 : 1 < Nat.card (Subgroup.center G) := by
        by_contra hle
        apply hZ_nt
        rw [Subgroup.eq_bot_iff_forall]
        intro x hx
        haveI : Subsingleton (Subgroup.center G) := Fintype.card_le_one_iff_subsingleton.mp (by
          rw [← Nat.card_eq_fintype_card]; omega)
        exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : Subgroup.center G) 1)
      obtain ⟨q, hq, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.card (Subgroup.center G) ≠ 1)
      haveI : Fact q.Prime := ⟨hq⟩
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card (G := Subgroup.center G) q
        (by rw [← Nat.card_eq_fintype_card]; exact hq_dvd)
      let N : Subgroup G := (Subgroup.zpowers x).map (Subgroup.center G).subtype
      have hN_card : Nat.card N = q := by
        have heq : Nat.card N = Nat.card (Subgroup.zpowers x) := Nat.card_congr
          (Equiv.ofBijective (fun y : Subgroup.zpowers x => (⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩ : N))
            ⟨fun a b h => Subtype.ext (Subtype.ext (by simpa using h)),
             fun ⟨_, y, hy, rfl⟩ => ⟨⟨y, hy⟩, rfl⟩⟩).symm
        rw [heq, Nat.card_zpowers, hx]
      haveI : N.Normal := by
        constructor
        intro y hy g
        rcases hy with ⟨z, hz, rfl⟩
        have hcomm : g * z.1 = z.1 * g := Subgroup.mem_center_iff.mp z.2 g
        have hconj : g * z.1 * g⁻¹ = z.1 := by rw [hcomm]; group
        change g * z.1 * g⁻¹ ∈ N
        rw [hconj]; exact ⟨z, hz, rfl⟩
      have hQ_lt : Nat.card (G ⧸ N) < n := by
        have hmul : Nat.card (G ⧸ N) * q = Nat.card G := by
          have := Subgroup.card_mul_index N; rw [Subgroup.index_eq_card, hN_card] at this; linarith
        have hpos : 0 < Nat.card (G ⧸ N) := Nat.card_pos
        have hq2 : 2 ≤ q := hq.two_le
        nlinarith
      exact IsSupersolvable.step G N q hq hN_card
        (ih (Nat.card (G ⧸ N)) hQ_lt (G ⧸ N) rfl inferInstance)

/-- Every finite nilpotent group satisfies the Herzog–Schönheim Conjecture. -/
theorem satisfiesHS_of_isNilpotent.{u, v}
    (G : Type u) [Group G] [Finite G] [Group.IsNilpotent G] :
    SatisfiesHS.{u, v} G :=
  satisfiesHS_of_isSupersolvable (isSupersolvable_of_isNilpotent (Nat.card G) G rfl inferInstance)

end QuotientHS
