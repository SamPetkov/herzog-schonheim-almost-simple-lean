import SupersolvableHS

/-!
# Subgroups of a product of the symmetric group on four letters with a cyclic group

Theorem Q2 handles this second family directly. Together with Theorem Q1,
it proves the Herzog–Schönheim property for groups satisfying CFSGOutEmbedding.
Applying this conclusion to all outer quotients requires a separate classification input.
-/

open scoped Pointwise BigOperators

namespace QuotientHS

open CosetFiberHS

-- ==============================================================================
-- SECTION 5: THEOREM Q2 — ALL SUBGROUPS Q ≤ S₄ × C (C FINITE CYCLIC) SATISFY HS!
-- ==============================================================================

/-- Local helper: element order divides cardinality of any finite subgroup containing it. -/
private theorem orderOf_dvd_card_of_mem {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} {x : G} (hx : x ∈ H) : orderOf x ∣ Nat.card H := by
  haveI : Fintype H := Fintype.ofFinite H
  have hord : orderOf (⟨x, hx⟩ : H) = orderOf x := (Subgroup.orderOf_coe ⟨x, hx⟩).symm
  rw [← hord]
  exact orderOf_dvd_natCard (⟨x, hx⟩ : H)

/-- Local helper: `x ^ Nat.card G = 1` in any finite group. -/
private theorem pow_natCard_eq_one {G : Type*} [Group G] [Finite G] (x : G) :
    x ^ Nat.card G = 1 := by
  haveI : Fintype G := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card]
  exact pow_card_eq_one

/-- Local helper: `Set.ncard` of a finite union of left cosets equals the Finset `biUnion` card. -/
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

/-- Specialized geometric sum bound for `q = 2`. -/
private theorem sum_two_pow_lt {k : ℕ} {s : Finset ℕ} (hs : ∀ i ∈ s, i ≤ k) :
    (∑ i ∈ s, ((2 ^ i : ℕ) : ℚ)) < 2 * ((2 ^ k : ℕ) : ℚ) := by
  have hlt := sum_prime_pow_lt (q := 2) (k := k) (by decide) hs
  have h2 : ((2 : ℕ) : ℚ) / (((2 : ℕ) : ℚ) - 1) = 2 := by norm_num
  rwa [h2] at hlt

/-- Specialized geometric sum bound for `q = 3`. -/
private theorem sum_three_pow_le {k : ℕ} {s : Finset ℕ} (hs : ∀ i ∈ s, i ≤ k) :
    (∑ i ∈ s, ((3 ^ i : ℕ) : ℚ)) ≤ (3 : ℚ) / 2 * ((3 ^ k : ℕ) : ℚ) := by
  have hlt := sum_prime_pow_lt (q := 3) (k := k) (by decide) hs
  have h3 : ((3 : ℕ) : ℚ) / (((3 : ℕ) : ℚ) - 1) = (3 : ℚ) / 2 := by norm_num
  rw [h3] at hlt
  exact le_of_lt hlt

/-- Divisibility of subgroup cardinalities from inclusion. -/
private theorem card_dvd_of_le {G : Type*} [Group G] [Finite G]
    {A B : Subgroup G} (h : A ≤ B) : Nat.card A ∣ Nat.card B := by
  have heq : Nat.card (A.subgroupOf B) = Nat.card A := Nat.card_congr
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun y => ⟨⟨y.1, h y.2⟩, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← heq]
  exact Subgroup.card_subgroup_dvd_card (A.subgroupOf B)

/-- Cardinality of an intersection of two left cosets is bounded by `gcd(|L₁|, |L₂|)`. -/
theorem card_coset_inter_le_gcd {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (a b : G) (L₁ L₂ : Subgroup G) [DecidablePred (· ∈ L₁)] [DecidablePred (· ∈ L₂)] :
    (((Finset.univ.filter (· ∈ L₁)).image (a * ·)) ∩
      ((Finset.univ.filter (· ∈ L₂)).image (b * ·))).card ≤
      Nat.gcd (Nat.card L₁) (Nat.card L₂) := by
  classical
  let C₁ : Finset G := (Finset.univ.filter (· ∈ L₁)).image (a * ·)
  let C₂ : Finset G := (Finset.univ.filter (· ∈ L₂)).image (b * ·)
  by_cases hne : (C₁ ∩ C₂).Nonempty
  · obtain ⟨x, hx⟩ := hne
    rcases Finset.mem_inter.mp hx with ⟨hx₁, hx₂⟩
    rcases Finset.mem_image.mp hx₁ with ⟨u₁, hu₁, hu₁_eq⟩
    rcases Finset.mem_image.mp hx₂ with ⟨u₂, hu₂, hu₂_eq⟩
    have hu₁_L : u₁ ∈ L₁ := (Finset.mem_filter.mp hu₁).2
    have hu₂_L : u₂ ∈ L₂ := (Finset.mem_filter.mp hu₂).2
    have hset : C₁ ∩ C₂ = (Finset.univ.filter (· ∈ L₁ ⊓ L₂)).image (x * ·) := by
      ext g
      simp only [C₁, C₂, Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, Subgroup.mem_inf]
      constructor
      · rintro ⟨⟨h₁, hh₁, rfl⟩, ⟨h₂, hh₂, hh₂_eq⟩⟩
        refine ⟨x⁻¹ * (a * h₁), ⟨?_, ?_⟩, by group⟩
        · rw [← hu₁_eq]
          have h1 : (a * u₁)⁻¹ * (a * h₁) = u₁⁻¹ * h₁ := by group
          rw [h1]; exact L₁.mul_mem (L₁.inv_mem hu₁_L) hh₁
        · rw [← hu₂_eq, ← hh₂_eq]
          have h2 : (b * u₂)⁻¹ * (b * h₂) = u₂⁻¹ * h₂ := by group
          rw [h2]; exact L₂.mul_mem (L₂.inv_mem hu₂_L) hh₂
      · rintro ⟨h, ⟨hh₁, hh₂⟩, rfl⟩
        refine ⟨⟨u₁ * h, L₁.mul_mem hu₁_L hh₁, ?_⟩, ⟨u₂ * h, L₂.mul_mem hu₂_L hh₂, ?_⟩⟩
        · rw [← hu₁_eq]; group
        · rw [← hu₂_eq]; group
    have hcard : (C₁ ∩ C₂).card = Nat.card (L₁ ⊓ L₂ : Subgroup G) := by
      rw [hset, Finset.card_image_of_injective _ (mul_right_injective x),
          Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hcard]
    have hdvd : Nat.card (L₁ ⊓ L₂ : Subgroup G) ∣ Nat.gcd (Nat.card L₁) (Nat.card L₂) :=
      Nat.dvd_gcd (card_dvd_of_le inf_le_left) (card_dvd_of_le inf_le_right)
    have hgcd_pos : 0 < Nat.gcd (Nat.card L₁) (Nat.card L₂) :=
      Nat.gcd_pos_of_pos_left _ (Nat.card_pos (α := L₁))
    exact Nat.le_of_dvd hgcd_pos hdvd
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- Greedy inclusion-exclusion lower bound (in `ℕ`, zero underflow):
`∑_{k < m} |C k| ≤ |⋃_{k < m} C k| + ∑_{k < m} ∑_{i < k} |C i ∩ C k|`. -/
theorem sum_card_le_card_biUnion_add_inter {α : Type*} [DecidableEq α]
    (C : ℕ → Finset α) (m : ℕ) :
    (∑ k ∈ Finset.range m, (C k).card) ≤
      ((Finset.range m).biUnion C).card +
        ∑ k ∈ Finset.range m, ∑ i ∈ Finset.range k, (C i ∩ C k).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_add_one, Finset.biUnion_insert]
    have hstep : ((Finset.range m).biUnion C).card + (C m).card ≤
        (C m ∪ (Finset.range m).biUnion C).card +
          ∑ i ∈ Finset.range m, (C i ∩ C m).card := by
      have hunion := Finset.card_union_add_card_inter (C m) ((Finset.range m).biUnion C)
      have hinter_eq : C m ∩ (Finset.range m).biUnion C =
          (Finset.range m).biUnion (fun i => C i ∩ C m) := by
        ext x; simp only [Finset.mem_inter, Finset.mem_biUnion]; tauto
      have hinter_le : (C m ∩ (Finset.range m).biUnion C).card ≤
          ∑ i ∈ Finset.range m, (C i ∩ C m).card := by
        rw [hinter_eq]; exact Finset.card_biUnion_le
      omega
    omega

/-- Coset-union bound `< 3 * |W|` for any finite `2`-group (in fact `< 2 * |W|`). -/
theorem coset_union_bound_lt_three_of_card_two_pow {G : Type*} [Group G] [Finite G]
    {r : ℕ} (hG : Nat.card G = 2 ^ r)
    {J : Type*} (s : Finset J) (hs : s.Nonempty) (a : J → G) (L : J → Subgroup G)
    (hinj : Set.InjOn (fun j => Nat.card (L j)) (s : Set J)) :
    (∑ j ∈ s, (Nat.card (L j) : ℚ)) <
      3 * (Set.ncard (⋃ j ∈ s, a j • (L j : Set G)) : ℚ) := by
  classical
  haveI : Fintype G := Fintype.ofFinite G
  rw [card_coset_union_eq_finset]
  let W : Finset G := s.biUnion (fun j => (Finset.univ.filter (· ∈ L j)).image (a j * ·))
  have hpow : ∀ j, ∃ k ≤ r, Nat.card (L j) = 2 ^ k := fun j =>
    (Nat.dvd_prime_pow Nat.prime_two).mp (hG ▸ Subgroup.card_subgroup_dvd_card (L j))
  let kOf (j : J) : ℕ := Classical.choose (hpow j)
  have hk_spec : ∀ j, Nat.card (L j) = 2 ^ (kOf j) := fun j => (Classical.choose_spec (hpow j)).2
  obtain ⟨jmax, hjmax_s, hjmax_max⟩ := Finset.exists_max_image s kOf hs
  have hkinj : Set.InjOn kOf (s : Set J) := fun j₁ hj₁ j₂ hj₂ heq =>
    hinj hj₁ hj₂ (by dsimp only; rw [hk_spec j₁, hk_spec j₂, heq])
  have hsum_lt : (∑ j ∈ s, (Nat.card (L j) : ℚ)) < 2 * ((2 ^ (kOf jmax) : ℕ) : ℚ) := by
    have hcast : (∑ j ∈ s, (Nat.card (L j) : ℚ)) = ∑ j ∈ s, ((2 ^ (kOf j) : ℕ) : ℚ) :=
      Finset.sum_congr rfl (fun j _ => by rw [hk_spec j])
    rw [hcast, ← Finset.sum_image (f := fun k => ((2 ^ k : ℕ) : ℚ)) hkinj]
    exact sum_two_pow_lt (fun k hk => by rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩; exact hjmax_max j hj)
  have hW_ge : 2 ^ (kOf jmax) ≤ W.card := by
    have hsub : (Finset.univ.filter (· ∈ L jmax)).image (a jmax * ·) ⊆ W :=
      Finset.subset_biUnion_of_mem (fun k => (Finset.univ.filter (· ∈ L k)).image (a k * ·)) hjmax_s
    calc 2 ^ (kOf jmax) = Nat.card (L jmax) := (hk_spec jmax).symm
      _ = ((Finset.univ.filter (· ∈ L jmax)).image (a jmax * ·)).card := by
            rw [Finset.card_image_of_injective _ (mul_right_injective (a jmax)),
                Nat.card_eq_fintype_card, Fintype.card_subtype]
      _ ≤ W.card := Finset.card_le_card hsub
  have hW_q : ((2 ^ (kOf jmax) : ℕ) : ℚ) ≤ (W.card : ℚ) := by exact_mod_cast hW_ge
  have hpos : (0 : ℚ) < ((2 ^ (kOf jmax) : ℕ) : ℚ) := by positivity
  linarith

/-- **5-Line Coset-Union Bound for Any Group of Order `3 * 2^r`:**
For any finite group `G` of order `3 * 2^r` and any nonempty distinct-size coset family
`{a_j L_j : j ∈ s}`, `∑_{j ∈ s} |L_j| < 3 * |⋃_{j ∈ s} a_j L_j|`. -/
theorem coset_union_bound_lt_three_of_card_three_mul_two_pow {G : Type*} [Group G] [Finite G]
    {r : ℕ} (hG : Nat.card G = 3 * 2 ^ r)
    {J : Type*} (s : Finset J) (hs : s.Nonempty) (a : J → G) (L : J → Subgroup G)
    (hinj : Set.InjOn (fun j => Nat.card (L j)) (s : Set J)) :
    (∑ j ∈ s, (Nat.card (L j) : ℚ)) <
      3 * (Set.ncard (⋃ j ∈ s, a j • (L j : Set G)) : ℚ) := by
  classical
  haveI : Fintype G := Fintype.ofFinite G
  rw [card_coset_union_eq_finset]
  let W : Finset G := s.biUnion (fun j => (Finset.univ.filter (· ∈ L j)).image (a j * ·))
  let s₀ : Finset J := s.filter (fun j => ¬ 3 ∣ Nat.card (L j))
  let s₁ : Finset J := s.filter (fun j => 3 ∣ Nat.card (L j))
  have hpart : (∑ j ∈ s, (Nat.card (L j) : ℚ)) =
      (∑ j ∈ s₀, (Nat.card (L j) : ℚ)) + (∑ j ∈ s₁, (Nat.card (L j) : ℚ)) := by
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not s (fun j => 3 ∣ Nat.card (L j))
      (fun j => (Nat.card (L j) : ℚ))).symm
  have hpow₀ : ∀ j ∈ s₀, ∃ u ≤ r, Nat.card (L j) = 2 ^ u := by
    intro j hj
    have hdvd : Nat.card (L j) ∣ 3 * 2 ^ r := hG ▸ Subgroup.card_subgroup_dvd_card (L j)
    have hndvd : ¬ 3 ∣ Nat.card (L j) := (Finset.mem_filter.mp hj).2
    have hcop : Nat.Coprime (Nat.card (L j)) 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr hndvd).symm
    exact (Nat.dvd_prime_pow Nat.prime_two).mp (hcop.dvd_of_dvd_mul_left hdvd)
  have hpow₁ : ∀ j ∈ s₁, ∃ v ≤ r, Nat.card (L j) = 3 * 2 ^ v := by
    intro j hj
    have hdvd : Nat.card (L j) ∣ 3 * 2 ^ r := hG ▸ Subgroup.card_subgroup_dvd_card (L j)
    rcases (Finset.mem_filter.mp hj).2 with ⟨m, hm⟩
    rw [hm] at hdvd
    have hm_dvd : m ∣ 2 ^ r := (mul_dvd_mul_iff_left (by decide : (3 : ℕ) ≠ 0)).mp hdvd
    rcases (Nat.dvd_prime_pow Nat.prime_two).mp hm_dvd with ⟨v, hv, rfl⟩
    exact ⟨v, hv, hm⟩
  let uOf (j : J) : ℕ := if h : j ∈ s₀ then Classical.choose (hpow₀ j h) else 0
  let vOf (j : J) : ℕ := if h : j ∈ s₁ then Classical.choose (hpow₁ j h) else 0
  have hu_spec : ∀ j ∈ s₀, Nat.card (L j) = 2 ^ (uOf j) := fun j hj => by
    simp only [uOf, dif_pos hj]; exact (Classical.choose_spec (hpow₀ j hj)).2
  have hv_spec : ∀ j ∈ s₁, Nat.card (L j) = 3 * 2 ^ (vOf j) := fun j hj => by
    simp only [vOf, dif_pos hj]; exact (Classical.choose_spec (hpow₁ j hj)).2
  by_cases hs₁ : s₁ = ∅
  · have hs₀_eq : s₀ = s := by
      ext j; simp only [s₀, Finset.mem_filter, and_iff_left_iff_imp]
      intro hj h3
      have : j ∈ s₁ := Finset.mem_filter.mpr ⟨hj, h3⟩
      rw [hs₁] at this; exact Finset.notMem_empty j this
    have hs₀_ne : s₀.Nonempty := hs₀_eq.symm ▸ hs
    obtain ⟨j₀, hj₀, hj₀_max⟩ := Finset.exists_max_image s₀ uOf hs₀_ne
    have huinj : Set.InjOn uOf (s₀ : Set J) := fun j₁ hj₁ j₂ hj₂ heq =>
      hinj (Finset.mem_filter.mp hj₁).1 (Finset.mem_filter.mp hj₂).1
        (by dsimp only; rw [hu_spec j₁ hj₁, hu_spec j₂ hj₂, heq])
    have hsum₀ : (∑ j ∈ s₀, (Nat.card (L j) : ℚ)) < 2 * ((2 ^ (uOf j₀) : ℕ) : ℚ) := by
      have hcast : (∑ j ∈ s₀, (Nat.card (L j) : ℚ)) = ∑ j ∈ s₀, ((2 ^ (uOf j) : ℕ) : ℚ) :=
        Finset.sum_congr rfl (fun j hj => by rw [hu_spec j hj])
      rw [hcast, ← Finset.sum_image (f := fun k => ((2 ^ k : ℕ) : ℚ)) huinj]
      exact sum_two_pow_lt (fun k hk => by rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩; exact hj₀_max j hj)
    have hW_ge : 2 ^ (uOf j₀) ≤ W.card := by
      calc 2 ^ (uOf j₀) = Nat.card (L j₀) := (hu_spec j₀ hj₀).symm
        _ = ((Finset.univ.filter (· ∈ L j₀)).image (a j₀ * ·)).card := by
              rw [Finset.card_image_of_injective _ (mul_right_injective (a j₀)),
                  Nat.card_eq_fintype_card, Fintype.card_subtype]
        _ ≤ W.card := Finset.card_le_card
              (Finset.subset_biUnion_of_mem (fun k => (Finset.univ.filter (· ∈ L k)).image (a k * ·))
                (Finset.mem_filter.mp hj₀).1)
    rw [hpart, hs₁, Finset.sum_empty, add_zero]
    have hW_q : ((2 ^ (uOf j₀) : ℕ) : ℚ) ≤ (W.card : ℚ) := by exact_mod_cast hW_ge
    have hpos : (0 : ℚ) < ((2 ^ (uOf j₀) : ℕ) : ℚ) := by positivity
    linarith
  · have hs₁_ne : s₁.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs₁
    obtain ⟨j₁, hj₁, hj₁_max⟩ := Finset.exists_max_image s₁ vOf hs₁_ne
    have hvinj : Set.InjOn vOf (s₁ : Set J) := fun a₁ ha₁ a₂ ha₂ heq =>
      hinj (Finset.mem_filter.mp ha₁).1 (Finset.mem_filter.mp ha₂).1
        (by dsimp only; rw [hv_spec a₁ ha₁, hv_spec a₂ ha₂, heq])
    have hsum₁ : (∑ j ∈ s₁, (Nat.card (L j) : ℚ)) < 6 * ((2 ^ (vOf j₁) : ℕ) : ℚ) := by
      have hcast : (∑ j ∈ s₁, (Nat.card (L j) : ℚ)) = 3 * ∑ j ∈ s₁, ((2 ^ (vOf j) : ℕ) : ℚ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj; rw [hv_spec j hj]; push_cast; ring
      rw [hcast, ← Finset.sum_image (f := fun k => ((2 ^ k : ℕ) : ℚ)) hvinj]
      have hlt := sum_two_pow_lt (k := vOf j₁) (s := s₁.image vOf)
        (fun k hk => by rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩; exact hj₁_max j hj)
      linarith
    by_cases hs₀ : s₀ = ∅
    · have hW_ge : 3 * 2 ^ (vOf j₁) ≤ W.card := by
        calc 3 * 2 ^ (vOf j₁) = Nat.card (L j₁) := (hv_spec j₁ hj₁).symm
          _ = ((Finset.univ.filter (· ∈ L j₁)).image (a j₁ * ·)).card := by
                rw [Finset.card_image_of_injective _ (mul_right_injective (a j₁)),
                    Nat.card_eq_fintype_card, Fintype.card_subtype]
          _ ≤ W.card := Finset.card_le_card
                (Finset.subset_biUnion_of_mem (fun k => (Finset.univ.filter (· ∈ L k)).image (a k * ·))
                  (Finset.mem_filter.mp hj₁).1)
      rw [hpart, hs₀, Finset.sum_empty, zero_add]
      have hW_q : (3 : ℚ) * ((2 ^ (vOf j₁) : ℕ) : ℚ) ≤ (W.card : ℚ) := by exact_mod_cast hW_ge
      have hpos : (0 : ℚ) < ((2 ^ (vOf j₁) : ℕ) : ℚ) := by positivity
      linarith
    · have hs₀_ne : s₀.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs₀
      obtain ⟨j₀, hj₀, hj₀_max⟩ := Finset.exists_max_image s₀ uOf hs₀_ne
      have huinj : Set.InjOn uOf (s₀ : Set J) := fun a₁ ha₁ a₂ ha₂ heq =>
        hinj (Finset.mem_filter.mp ha₁).1 (Finset.mem_filter.mp ha₂).1
          (by dsimp only; rw [hu_spec a₁ ha₁, hu_spec a₂ ha₂, heq])
      have hsum₀ : (∑ j ∈ s₀, (Nat.card (L j) : ℚ)) < 2 * ((2 ^ (uOf j₀) : ℕ) : ℚ) := by
        have hcast : (∑ j ∈ s₀, (Nat.card (L j) : ℚ)) = ∑ j ∈ s₀, ((2 ^ (uOf j) : ℕ) : ℚ) :=
          Finset.sum_congr rfl (fun j hj => by rw [hu_spec j hj])
        rw [hcast, ← Finset.sum_image (f := fun k => ((2 ^ k : ℕ) : ℚ)) huinj]
        exact sum_two_pow_lt (fun k hk => by rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩; exact hj₀_max j hj)
      let C₀ : Finset G := (Finset.univ.filter (· ∈ L j₀)).image (a j₀ * ·)
      let C₁ : Finset G := (Finset.univ.filter (· ∈ L j₁)).image (a j₁ * ·)
      have hC₀_card : C₀.card = 2 ^ (uOf j₀) := by
        rw [Finset.card_image_of_injective _ (mul_right_injective (a j₀)),
            ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        exact hu_spec j₀ hj₀
      have hC₁_card : C₁.card = 3 * 2 ^ (vOf j₁) := by
        rw [Finset.card_image_of_injective _ (mul_right_injective (a j₁)),
            ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        exact hv_spec j₁ hj₁
      have hgcd : Nat.gcd (Nat.card (L j₀)) (Nat.card (L j₁)) = 2 ^ min (uOf j₀) (vOf j₁) := by
        rw [hu_spec j₀ hj₀, hv_spec j₁ hj₁]
        have hcop : Nat.Coprime 3 (2 ^ (uOf j₀)) := (by decide : Nat.Coprime 3 2).pow_right _
        rw [hcop.gcd_mul_left_cancel_right]
        rcases le_total (uOf j₀) (vOf j₁) with hle | hle
        · rw [min_eq_left hle, Nat.gcd_eq_left (Nat.pow_dvd_pow 2 hle)]
        · rw [min_eq_right hle, Nat.gcd_eq_right (Nat.pow_dvd_pow 2 hle)]
      have hinter_le : (C₀ ∩ C₁).card ≤ 2 ^ min (uOf j₀) (vOf j₁) :=
        hgcd ▸ card_coset_inter_le_gcd (a j₀) (a j₁) (L j₀) (L j₁)
      have hunion_sub : C₀ ∪ C₁ ⊆ W := Finset.union_subset
        (Finset.subset_biUnion_of_mem (fun k => (Finset.univ.filter (· ∈ L k)).image (a k * ·))
          (Finset.mem_filter.mp hj₀).1)
        (Finset.subset_biUnion_of_mem (fun k => (Finset.univ.filter (· ∈ L k)).image (a k * ·))
          (Finset.mem_filter.mp hj₁).1)
      have hW_ineq : 2 ^ (uOf j₀) + 3 * 2 ^ (vOf j₁) ≤ W.card + 2 ^ min (uOf j₀) (vOf j₁) := by
        have h1 := Finset.card_union_add_card_inter C₀ C₁
        have h2 : (C₀ ∪ C₁).card ≤ W.card := Finset.card_le_card hunion_sub
        omega
      have hmin_le : 3 * 2 ^ min (uOf j₀) (vOf j₁) ≤ 2 ^ (uOf j₀) + 3 * 2 ^ (vOf j₁) := by
        rcases le_total (uOf j₀) (vOf j₁) with hle | hle
        · rw [min_eq_left hle]
          have hpow_le : 2 ^ (uOf j₀) ≤ 2 ^ (vOf j₁) := Nat.pow_le_pow_right (by decide) hle
          omega
        · rw [min_eq_right hle]; omega
      have hW_q : ((2 ^ (uOf j₀) : ℕ) : ℚ) + 3 * ((2 ^ (vOf j₁) : ℕ) : ℚ) ≤
          (W.card : ℚ) + ((2 ^ min (uOf j₀) (vOf j₁) : ℕ) : ℚ) := by exact_mod_cast hW_ineq
      have hmin_q : 3 * ((2 ^ min (uOf j₀) (vOf j₁) : ℕ) : ℚ) ≤
          ((2 ^ (uOf j₀) : ℕ) : ℚ) + 3 * ((2 ^ (vOf j₁) : ℕ) : ℚ) := by exact_mod_cast hmin_le
      rw [hpart]
      linarith

/-- Factorization of a `{2, 3}`-number as `2^u * 3^v`. -/
private theorem eq_two_pow_mul_three_pow_of_primeFactors {n : ℕ} (hn : n ≠ 0)
    (h23 : ∀ p ∈ n.primeFactors, p = 2 ∨ p = 3) :
    n = 2 ^ (n.factorization 2) * 3 ^ (n.factorization 3) := by
  have hprod := Nat.factorization_prod_pow_eq_self hn
  have hsub : n.primeFactors ⊆ ({2, 3} : Finset ℕ) := by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton]; exact h23 p hp
  have h1 : n.factorization.prod (fun p k => p ^ k) =
      ∏ p ∈ ({2, 3} : Finset ℕ), p ^ (n.factorization p) := by
    rw [Finsupp.prod]
    apply Finset.prod_subset hsub
    intro p _ hp_not
    have h0 : n.factorization p = 0 := by
      by_contra hne
      have hp_mem : p ∈ n.primeFactors := by
        rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne
      exact hp_not hp_mem
    rw [h0, pow_zero]
  conv_lhs => rw [← hprod, h1, Finset.prod_pair (by decide : (2 : ℕ) ≠ 3)]

/-- **Pareto-Frontier Bound for ANY `{2, 3}`-Group:**
For any finite `{2, 3}`-group `B` and any nonempty distinct-size coset family `{a_j L_j : j ∈ s}`,
`∑_{j ∈ s} |L_j| < 4 * |⋃_{j ∈ s} a_j L_j|`. -/
theorem two_three_coset_union_lt_four {B : Type*} [Group B] [Finite B]
    (h23 : ∀ p ∈ (Nat.card B).primeFactors, p = 2 ∨ p = 3)
    {J : Type*} (s : Finset J) (hs : s.Nonempty) (a : J → B) (L : J → Subgroup B)
    (hinj : Set.InjOn (fun j => Nat.card (L j)) (s : Set J)) :
    (∑ j ∈ s, (Nat.card (L j) : ℚ)) <
      4 * (Set.ncard (⋃ j ∈ s, a j • (L j : Set B)) : ℚ) := by
  classical
  haveI : Fintype B := Fintype.ofFinite B
  rw [card_coset_union_eq_finset]
  let W : Finset B := s.biUnion (fun j => (Finset.univ.filter (· ∈ L j)).image (a j * ·))
  let u (j : J) : ℕ := (Nat.card (L j)).factorization 2
  let v (j : J) : ℕ := (Nat.card (L j)).factorization 3
  have hfac : ∀ j, Nat.card (L j) = 2 ^ (u j) * 3 ^ (v j) := by
    intro j
    apply eq_two_pow_mul_three_pow_of_primeFactors (ne_of_gt (Nat.card_pos (α := L j)))
    intro p hp
    apply h23 p
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      dvd_trans (Nat.dvd_of_mem_primeFactors hp) (Subgroup.card_subgroup_dvd_card (L j)),
      ne_of_gt (Nat.card_pos (α := B))⟩
  have huv_inj : Set.InjOn (fun j => (u j, v j)) (s : Set J) := by
    intro j₁ hj₁ j₂ hj₂ heq
    have hu : u j₁ = u j₂ := congrArg Prod.fst heq
    have hv : v j₁ = v j₂ := congrArg Prod.snd heq
    exact hinj hj₁ hj₂ (by dsimp only; rw [hfac j₁, hfac j₂, hu, hv])
  let P : Finset J := s.filter (fun j => ∀ k ∈ s, u j ≤ u k → v j ≤ v k → k = j)
  have hdom : ∀ j ∈ s, ∃ k ∈ P, u j ≤ u k ∧ v j ≤ v k := by
    intro j hj
    let D := s.filter (fun k => u j ≤ u k ∧ v j ≤ v k)
    have hD_ne : D.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj, le_rfl, le_rfl⟩⟩
    obtain ⟨k, hkD, hk_max⟩ := Finset.exists_max_image D (fun x => u x + v x) hD_ne
    rcases Finset.mem_filter.mp hkD with ⟨hks, huk, hvk⟩
    refine ⟨k, Finset.mem_filter.mpr ⟨hks, ?_⟩, huk, hvk⟩
    intro m hms hkm_u hkm_v
    have hmD : m ∈ D := Finset.mem_filter.mpr ⟨hms, le_trans huk hkm_u, le_trans hvk hkm_v⟩
    have hsum_le : u m + v m ≤ u k + v k := hk_max m hmD
    have hu_eq : u m = u k := by omega
    have hv_eq : v m = v k := by omega
    exact huv_inj hms hks (Prod.ext hu_eq hv_eq)
  have hP_ne : P.Nonempty := by
    obtain ⟨j, hj⟩ := hs
    obtain ⟨k, hkP, _⟩ := hdom j hj
    exact ⟨k, hkP⟩
  have hv_inj_P : Set.InjOn v (P : Set J) := by
    intro j₁ hj₁ j₂ hj₂ hveq
    have h1 := (Finset.mem_filter.mp hj₁).2
    have h2 := (Finset.mem_filter.mp hj₂).2
    rcases le_total (u j₁) (u j₂) with hle | hle
    · exact (h1 j₂ (Finset.mem_filter.mp hj₂).1 hle (by omega)).symm
    · exact h2 j₁ (Finset.mem_filter.mp hj₁).1 hle (by omega)
  let Vset : Finset ℕ := P.image v
  let r : ℕ := Vset.card
  have hr_pos : 0 < r := Finset.card_pos.mpr (hP_ne.image v)
  let Vemb : Fin r ↪o ℕ := Vset.orderEmbOfFin rfl
  have hV_mem : ∀ k : Fin r, Vemb k ∈ Vset := fun k => Vset.orderEmbOfFin_mem rfl k
  obtain ⟨j₀_def, _⟩ := hP_ne
  let pOf (k : Fin r) : J := Classical.choose (Finset.mem_image.mp (hV_mem k))
  let U (k : Fin r) : ℕ := u (pOf k)
  let V (k : Fin r) : ℕ := Vemb k
  have hpOf_spec : ∀ k : Fin r, pOf k ∈ P ∧ v (pOf k) = V k := fun k =>
    Classical.choose_spec (Finset.mem_image.mp (hV_mem k))
  have hpOf_s : ∀ k : Fin r, pOf k ∈ s := fun k => (Finset.mem_filter.mp (hpOf_spec k).1).1
  have hV_strict : ∀ {i k : Fin r}, i < k → V i < V k := fun h => Vemb.strictMono h
  have hU_anti : ∀ {i k : Fin r}, i < k → U k < U i := by
    intro i k hik
    by_contra hle
    have hle' : U i ≤ U k := by omega
    have hVle : V i ≤ V k := le_of_lt (hV_strict hik)
    have hpi := (Finset.mem_filter.mp (hpOf_spec i).1).2
    have heq : pOf k = pOf i := hpi (pOf k) (hpOf_s k) hle'
      (by rw [(hpOf_spec i).2, (hpOf_spec k).2]; exact hVle)
    have hVeq : V k = V i := by rw [← (hpOf_spec k).2, ← (hpOf_spec i).2, heq]
    exact ne_of_gt (hV_strict hik) hVeq
  have hP_surj : ∀ j ∈ P, ∃ k : Fin r, pOf k = j := by
    intro j hjP
    have hmem : v j ∈ Vset := Finset.mem_image_of_mem v hjP
    have hrange : v j ∈ Set.range Vemb := by
      rw [Finset.range_orderEmbOfFin]; exact hmem
    rcases hrange with ⟨k, hk⟩
    refine ⟨k, hv_inj_P (hpOf_spec k).1 hjP ((hpOf_spec k).2.trans hk)⟩
  let S : ℚ := ∑ k : Fin r, ((2 ^ (U k) * 3 ^ (V k) : ℕ) : ℚ)
  let T : ℚ := ∑ k : Fin r, if h : 0 < k.val then
      ((2 ^ (U k) * 3 ^ (V ⟨k.val - 1, by omega⟩) : ℕ) : ℚ) else 0
  -- Step 1: 3 * T ≤ S
  have h3T_le_S : 3 * T ≤ S := by
    simp only [S, T, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    by_cases hk : 0 < k.val
    · rw [dif_pos hk]
      have hlt : (⟨k.val - 1, by omega⟩ : Fin r) < k := Fin.mk_lt_mk.mpr (by omega)
      have hVlt : V ⟨k.val - 1, by omega⟩ < V k := hV_strict hlt
      have hpow : 3 * 3 ^ (V ⟨k.val - 1, by omega⟩) ≤ 3 ^ (V k) := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have hmul : 3 * (2 ^ (U k) * 3 ^ (V ⟨k.val - 1, by omega⟩)) ≤ 2 ^ (U k) * 3 ^ (V k) := by
        calc 3 * (2 ^ (U k) * 3 ^ (V ⟨k.val - 1, by omega⟩))
            = 2 ^ (U k) * (3 * 3 ^ (V ⟨k.val - 1, by omega⟩)) := by ring
          _ ≤ 2 ^ (U k) * 3 ^ (V k) := Nat.mul_le_mul_left _ hpow
      exact_mod_cast hmul
    · rw [dif_neg hk, mul_zero]; positivity
  -- Step 2: Upper bound ∑_{j ∈ s} |L j| < 3 * (S - T)
  have hupper : (∑ j ∈ s, (Nat.card (L j) : ℚ)) < 3 * (S - T) := by
    have hk_ex : ∀ j ∈ s, (Finset.univ.filter (fun k : Fin r => v j ≤ V k)).Nonempty := by
      intro j hj
      obtain ⟨m, hmP, _, hvm⟩ := hdom j hj
      obtain ⟨k, rfl⟩ := hP_surj m hmP
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, by rwa [← (hpOf_spec k).2]⟩⟩
    let kOf (j : J) : Fin r :=
      if h : j ∈ s then (Finset.univ.filter (fun k : Fin r => v j ≤ V k)).min' (hk_ex j h)
      else ⟨0, hr_pos⟩
    have hkOf_v : ∀ j ∈ s, v j ≤ V (kOf j) := fun j hj => by
      simp only [kOf, dif_pos hj]
      exact (Finset.mem_filter.mp (Finset.min'_mem _ (hk_ex j hj))).2
    have hkOf_min : ∀ j ∈ s, ∀ k : Fin r, v j ≤ V k → kOf j ≤ k := fun j hj k hk => by
      simp only [kOf, dif_pos hj]
      exact Finset.min'_le _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
    have hkOf_u : ∀ j ∈ s, u j ≤ U (kOf j) := by
      intro j hj
      obtain ⟨m, hmP, hum, hvm⟩ := hdom j hj
      obtain ⟨k, rfl⟩ := hP_surj m hmP
      have hle_k : kOf j ≤ k := hkOf_min j hj k (by rwa [← (hpOf_spec k).2])
      have hUle : U k ≤ U (kOf j) := by
        rcases eq_or_lt_of_le hle_k with heq | hlt
        · rw [heq]
        · exact le_of_lt (hU_anti hlt)
      exact le_trans hum hUle
    have hpart : (∑ j ∈ s, (Nat.card (L j) : ℚ)) =
        ∑ k : Fin r, ∑ j ∈ s.filter (fun j => kOf j = k), (Nat.card (L j) : ℚ) := by
      simpa using (Finset.sum_fiberwise_of_maps_to (s := s) (t := Finset.univ)
        (g := kOf) (fun _ _ => Finset.mem_univ _) (fun j => (Nat.card (L j) : ℚ))).symm
    have hrhs : 3 * (S - T) = ∑ k : Fin r,
        3 * (((2 ^ (U k) * 3 ^ (V k) : ℕ) : ℚ) -
          if h : 0 < k.val then ((2 ^ (U k) * 3 ^ (V ⟨k.val - 1, by omega⟩) : ℕ) : ℚ) else 0) := by
      simp only [S, T, ← Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hpart, hrhs]
    have huniv_ne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr_pos⟩, Finset.mem_univ _⟩
    apply Finset.sum_lt_sum_of_nonempty huniv_ne
    intro k _
    let sk := s.filter (fun j => kOf j = k)
    have hsum_2 : (∑ a ∈ Finset.range (U k + 1), ((2 ^ a : ℕ) : ℚ)) < 2 * ((2 ^ (U k) : ℕ) : ℚ) :=
      sum_two_pow_lt (fun i hi => Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    by_cases hk : 0 < k.val
    · rw [dif_pos hk]
      let prev : Fin r := ⟨k.val - 1, by omega⟩
      have hVlt : V prev < V k := hV_strict (Fin.mk_lt_mk.mpr (by omega))
      let rect : Finset (ℕ × ℕ) := Finset.range (U k + 1) ×ˢ Finset.Ioc (V prev) (V k)
      have hsub_rect : sk.image (fun j => (u j, v j)) ⊆ rect := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨j, hjsk, rfl⟩
        rcases Finset.mem_filter.mp hjsk with ⟨hjs, hjk⟩
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_Ioc]
        refine ⟨Nat.lt_succ_of_le (hjk ▸ hkOf_u j hjs), ?_, hjk ▸ hkOf_v j hjs⟩
        by_contra hle
        have hle' : v j ≤ V prev := by omega
        have hmin := hkOf_min j hjs prev hle'
        rw [hjk] at hmin
        have : k.val ≤ k.val - 1 := hmin
        omega
      have hsum_sk : (∑ j ∈ sk, (Nat.card (L j) : ℚ)) ≤
          (∑ a ∈ Finset.range (U k + 1), ((2 ^ a : ℕ) : ℚ)) *
            (∑ b ∈ Finset.Ioc (V prev) (V k), ((3 ^ b : ℕ) : ℚ)) := by
        have hcast : (∑ j ∈ sk, (Nat.card (L j) : ℚ)) =
            ∑ j ∈ sk, ((2 ^ (u j) : ℕ) : ℚ) * ((3 ^ (v j) : ℕ) : ℚ) :=
          Finset.sum_congr rfl (fun j _ => by rw [hfac j]; push_cast; rfl)
        rw [hcast]
        have hinj_sk : Set.InjOn (fun j => (u j, v j)) (sk : Set J) :=
          huv_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
        rw [← Finset.sum_image (f := fun p : ℕ × ℕ => ((2 ^ p.1 : ℕ) : ℚ) * ((3 ^ p.2 : ℕ) : ℚ)) hinj_sk]
        calc
          ∑ p ∈ sk.image (fun j => (u j, v j)), ((2 ^ p.1 : ℕ) : ℚ) * ((3 ^ p.2 : ℕ) : ℚ)
              ≤ ∑ p ∈ rect, ((2 ^ p.1 : ℕ) : ℚ) * ((3 ^ p.2 : ℕ) : ℚ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_rect (fun _ _ _ => by positivity)
          _ = (∑ a ∈ Finset.range (U k + 1), ((2 ^ a : ℕ) : ℚ)) *
                (∑ b ∈ Finset.Ioc (V prev) (V k), ((3 ^ b : ℕ) : ℚ)) := by
                rw [Finset.sum_product, Finset.sum_mul]
                apply Finset.sum_congr rfl; intro a _; rw [Finset.mul_sum]
      have hsum_3 : (∑ b ∈ Finset.Ioc (V prev) (V k), ((3 ^ b : ℕ) : ℚ)) =
          (3 : ℚ) / 2 * (((3 ^ (V k) : ℕ) : ℚ) - ((3 ^ (V prev) : ℕ) : ℚ)) := by
        have hIoc : Finset.Ioc (V prev) (V k) =
            Finset.range (V k + 1) \ Finset.range (V prev + 1) := by
          ext b; simp only [Finset.mem_Ioc, Finset.mem_sdiff, Finset.mem_range]; omega
        have hsub : Finset.range (V prev + 1) ⊆ Finset.range (V k + 1) :=
          Finset.range_mono (by omega)
        rw [hIoc, Finset.sum_sdiff_eq_sub hsub]
        have hg1 : (∑ b ∈ Finset.range (V k + 1), ((3 ^ b : ℕ) : ℚ)) * 2 =
            (3 : ℚ) ^ (V k + 1) - 1 := by
          have := geom_sum_mul (3 : ℚ) (V k + 1)
          have hcast : ∀ b ∈ Finset.range (V k + 1), ((3 ^ b : ℕ) : ℚ) = (3 : ℚ) ^ b :=
            fun b _ => by push_cast; rfl
          rw [Finset.sum_congr rfl hcast]; linarith
        have hg2 : (∑ b ∈ Finset.range (V prev + 1), ((3 ^ b : ℕ) : ℚ)) * 2 =
            (3 : ℚ) ^ (V prev + 1) - 1 := by
          have := geom_sum_mul (3 : ℚ) (V prev + 1)
          have hcast : ∀ b ∈ Finset.range (V prev + 1), ((3 ^ b : ℕ) : ℚ) = (3 : ℚ) ^ b :=
            fun b _ => by push_cast; rfl
          rw [Finset.sum_congr rfl hcast]; linarith
        have hp1 : (3 : ℚ) ^ (V k + 1) = 3 * ((3 ^ (V k) : ℕ) : ℚ) := by push_cast; rw [pow_succ']
        have hp2 : (3 : ℚ) ^ (V prev + 1) = 3 * ((3 ^ (V prev) : ℕ) : ℚ) := by push_cast; rw [pow_succ']
        linarith
      have hdiff_pos : (0 : ℚ) < ((3 ^ (V k) : ℕ) : ℚ) - ((3 ^ (V prev) : ℕ) : ℚ) := by
        have hlt3 : 3 ^ (V prev) < 3 ^ (V k) := Nat.pow_lt_pow_right (by decide) hVlt
        have hltq : ((3 ^ (V prev) : ℕ) : ℚ) < ((3 ^ (V k) : ℕ) : ℚ) := by exact_mod_cast hlt3
        linarith
      have hprod_lt :
          (∑ a ∈ Finset.range (U k + 1), ((2 ^ a : ℕ) : ℚ)) *
            ((3 : ℚ) / 2 * (((3 ^ (V k) : ℕ) : ℚ) - ((3 ^ (V prev) : ℕ) : ℚ))) <
          (2 * ((2 ^ (U k) : ℕ) : ℚ)) *
            ((3 : ℚ) / 2 * (((3 ^ (V k) : ℕ) : ℚ) - ((3 ^ (V prev) : ℕ) : ℚ))) :=
        mul_lt_mul_of_pos_right hsum_2 (by positivity)
      have hsimp : (2 * ((2 ^ (U k) : ℕ) : ℚ)) *
            ((3 : ℚ) / 2 * (((3 ^ (V k) : ℕ) : ℚ) - ((3 ^ (V prev) : ℕ) : ℚ))) =
          3 * (((2 ^ (U k) * 3 ^ (V k) : ℕ) : ℚ) - ((2 ^ (U k) * 3 ^ (V prev) : ℕ) : ℚ)) := by
        push_cast; ring
      rw [hsum_3] at hsum_sk
      linarith
    · rw [dif_neg hk, sub_zero]
      let rect : Finset (ℕ × ℕ) := Finset.range (U k + 1) ×ˢ Finset.range (V k + 1)
      have hsub_rect : sk.image (fun j => (u j, v j)) ⊆ rect := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨j, hjsk, rfl⟩
        rcases Finset.mem_filter.mp hjsk with ⟨hjs, hjk⟩
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨Nat.lt_succ_of_le (hjk ▸ hkOf_u j hjs), Nat.lt_succ_of_le (hjk ▸ hkOf_v j hjs)⟩
      have hsum_sk : (∑ j ∈ sk, (Nat.card (L j) : ℚ)) ≤
          (∑ a ∈ Finset.range (U k + 1), ((2 ^ a : ℕ) : ℚ)) *
            (∑ b ∈ Finset.range (V k + 1), ((3 ^ b : ℕ) : ℚ)) := by
        have hcast : (∑ j ∈ sk, (Nat.card (L j) : ℚ)) =
            ∑ j ∈ sk, ((2 ^ (u j) : ℕ) : ℚ) * ((3 ^ (v j) : ℕ) : ℚ) :=
          Finset.sum_congr rfl (fun j _ => by rw [hfac j]; push_cast; rfl)
        rw [hcast]
        have hinj_sk : Set.InjOn (fun j => (u j, v j)) (sk : Set J) :=
          huv_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
        rw [← Finset.sum_image (f := fun p : ℕ × ℕ => ((2 ^ p.1 : ℕ) : ℚ) * ((3 ^ p.2 : ℕ) : ℚ)) hinj_sk]
        calc
          ∑ p ∈ sk.image (fun j => (u j, v j)), ((2 ^ p.1 : ℕ) : ℚ) * ((3 ^ p.2 : ℕ) : ℚ)
              ≤ ∑ p ∈ rect, ((2 ^ p.1 : ℕ) : ℚ) * ((3 ^ p.2 : ℕ) : ℚ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_rect (fun _ _ _ => by positivity)
          _ = (∑ a ∈ Finset.range (U k + 1), ((2 ^ a : ℕ) : ℚ)) *
                (∑ b ∈ Finset.range (V k + 1), ((3 ^ b : ℕ) : ℚ)) := by
                rw [Finset.sum_product, Finset.sum_mul]
                apply Finset.sum_congr rfl; intro a _; rw [Finset.mul_sum]
      have hsum_3 : (∑ b ∈ Finset.range (V k + 1), ((3 ^ b : ℕ) : ℚ)) ≤
          (3 : ℚ) / 2 * ((3 ^ (V k) : ℕ) : ℚ) :=
        sum_three_pow_le (fun i hi => Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      have h3_pos : (0 : ℚ) < (∑ b ∈ Finset.range (V k + 1), ((3 ^ b : ℕ) : ℚ)) := by
        refine Finset.sum_pos (fun b _ => by positivity) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      have h2_nn : (0 : ℚ) ≤ 2 * ((2 ^ (U k) : ℕ) : ℚ) := by positivity
      calc
        ∑ j ∈ sk, (Nat.card (L j) : ℚ)
            ≤ (∑ a ∈ Finset.range (U k + 1), ((2 ^ a : ℕ) : ℚ)) *
                (∑ b ∈ Finset.range (V k + 1), ((3 ^ b : ℕ) : ℚ)) := hsum_sk
        _ < (2 * ((2 ^ (U k) : ℕ) : ℚ)) *
              (∑ b ∈ Finset.range (V k + 1), ((3 ^ b : ℕ) : ℚ)) :=
              mul_lt_mul_of_pos_right hsum_2 h3_pos
        _ ≤ (2 * ((2 ^ (U k) : ℕ) : ℚ)) * ((3 : ℚ) / 2 * ((3 ^ (V k) : ℕ) : ℚ)) :=
              mul_le_mul_of_nonneg_left hsum_3 h2_nn
        _ = 3 * ((2 ^ (U k) * 3 ^ (V k) : ℕ) : ℚ) := by push_cast; ring
  -- Step 3: Lower bound |W| ≥ S - (3/2) * T via greedy inclusion-exclusion on Pareto cosets
  have hlower : S - (3 : ℚ) / 2 * T ≤ (W.card : ℚ) := by
    let C (k : ℕ) : Finset B :=
      if h : k < r then (Finset.univ.filter (· ∈ L (pOf ⟨k, h⟩))).image (a (pOf ⟨k, h⟩) * ·)
      else ∅
    have hC_sub : (Finset.range r).biUnion C ⊆ W := by
      intro g hg
      rcases Finset.mem_biUnion.mp hg with ⟨k, hk, hgk⟩
      have hkr : k < r := Finset.mem_range.mp hk
      simp only [C, dif_pos hkr] at hgk
      exact Finset.mem_biUnion.mpr ⟨pOf ⟨k, hkr⟩, hpOf_s ⟨k, hkr⟩, hgk⟩
    have hC_card : ∀ k (hkr : k < r), (C k).card = 2 ^ (U ⟨k, hkr⟩) * 3 ^ (V ⟨k, hkr⟩) := by
      intro k hkr
      simp only [C, dif_pos hkr]
      rw [Finset.card_image_of_injective _ (mul_right_injective _),
          ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      have h1 := hfac (pOf ⟨k, hkr⟩)
      rw [(hpOf_spec ⟨k, hkr⟩).2] at h1
      exact h1
    have hS_eq : S = ∑ k ∈ Finset.range r, ((C k).card : ℚ) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => ((C k).card : ℚ)) r]
      simp only [S]
      apply Finset.sum_congr rfl
      intro k _
      rw [hC_card k.val k.isLt]
    have hgreedy_nat := sum_card_le_card_biUnion_add_inter C r
    have hbiUnion_le : ((Finset.range r).biUnion C).card ≤ W.card := Finset.card_le_card hC_sub
    have hgreedy_q : (∑ k ∈ Finset.range r, ((C k).card : ℚ)) ≤
        (W.card : ℚ) + ∑ k ∈ Finset.range r, ∑ i ∈ Finset.range k, (((C i ∩ C k).card : ℕ) : ℚ) := by
      have h1 : (∑ k ∈ Finset.range r, (C k).card) ≤
          W.card + ∑ k ∈ Finset.range r, ∑ i ∈ Finset.range k, (C i ∩ C k).card := by omega
      exact_mod_cast h1
    have hinter_bound : (∑ k ∈ Finset.range r, ∑ i ∈ Finset.range k, (((C i ∩ C k).card : ℕ) : ℚ)) ≤
        (3 : ℚ) / 2 * T := by
      have hT_range : (3 : ℚ) / 2 * T = ∑ k ∈ Finset.range r,
          if h : k < r then
            if h0 : 0 < k then (3 : ℚ) / 2 * ((2 ^ (U ⟨k, h⟩) * 3 ^ (V ⟨k - 1, by omega⟩) : ℕ) : ℚ)
            else 0
          else 0 := by
        simp only [T, Finset.mul_sum]
        rw [← Fin.sum_univ_eq_sum_range (fun k => if h : k < r then
          if h0 : 0 < k then (3 : ℚ) / 2 * ((2 ^ (U ⟨k, h⟩) * 3 ^ (V ⟨k - 1, by omega⟩) : ℕ) : ℚ)
          else 0 else 0) r]
        apply Finset.sum_congr rfl
        intro k _
        rw [dif_pos k.isLt]
        by_cases h0 : 0 < k.val
        · rw [dif_pos h0, dif_pos h0]
        · rw [dif_neg h0, dif_neg h0, mul_zero]
      rw [hT_range]
      apply Finset.sum_le_sum
      intro k hk
      have hkr : k < r := Finset.mem_range.mp hk
      rw [dif_pos hkr]
      by_cases h0 : 0 < k
      · rw [dif_pos h0]
        have hpair : ∀ i (hi : i ∈ Finset.range k),
            (((C i ∩ C k).card : ℕ) : ℚ) ≤
              ((2 ^ (U ⟨k, hkr⟩) : ℕ) : ℚ) * ((3 ^ (V ⟨i, lt_trans (Finset.mem_range.mp hi) hkr⟩) : ℕ) : ℚ) := by
          intro i hi
          have hik : i < k := Finset.mem_range.mp hi
          have hir : i < r := lt_trans hik hkr
          simp only [C, dif_pos hir, dif_pos hkr]
          have hle := card_coset_inter_le_gcd (a (pOf ⟨i, hir⟩)) (a (pOf ⟨k, hkr⟩))
            (L (pOf ⟨i, hir⟩)) (L (pOf ⟨k, hkr⟩))
          have hfi : Nat.card (L (pOf ⟨i, hir⟩)) = 2 ^ (U ⟨i, hir⟩) * 3 ^ (V ⟨i, hir⟩) := by
            have := hfac (pOf ⟨i, hir⟩); rwa [(hpOf_spec ⟨i, hir⟩).2] at this
          have hfk : Nat.card (L (pOf ⟨k, hkr⟩)) = 2 ^ (U ⟨k, hkr⟩) * 3 ^ (V ⟨k, hkr⟩) := by
            have := hfac (pOf ⟨k, hkr⟩); rwa [(hpOf_spec ⟨k, hkr⟩).2] at this
          have hlt_fin : (⟨i, hir⟩ : Fin r) < ⟨k, hkr⟩ := Fin.mk_lt_mk.mpr hik
          have hU_lt : U ⟨k, hkr⟩ < U ⟨i, hir⟩ := hU_anti hlt_fin
          have hV_lt : V ⟨i, hir⟩ < V ⟨k, hkr⟩ := hV_strict hlt_fin
          have hgcd_eq : Nat.gcd (Nat.card (L (pOf ⟨i, hir⟩))) (Nat.card (L (pOf ⟨k, hkr⟩))) =
              2 ^ (U ⟨k, hkr⟩) * 3 ^ (V ⟨i, hir⟩) := by
            rw [hfi, hfk]
            have h1 : 2 ^ (U ⟨i, hir⟩) * 3 ^ (V ⟨i, hir⟩) =
                (2 ^ (U ⟨k, hkr⟩) * 3 ^ (V ⟨i, hir⟩)) * 2 ^ (U ⟨i, hir⟩ - U ⟨k, hkr⟩) := by
              have hadd : U ⟨k, hkr⟩ + (U ⟨i, hir⟩ - U ⟨k, hkr⟩) = U ⟨i, hir⟩ := by omega
              calc 2 ^ (U ⟨i, hir⟩) * 3 ^ (V ⟨i, hir⟩)
                  = 2 ^ (U ⟨k, hkr⟩ + (U ⟨i, hir⟩ - U ⟨k, hkr⟩)) * 3 ^ (V ⟨i, hir⟩) := by rw [hadd]
                _ = (2 ^ (U ⟨k, hkr⟩) * 3 ^ (V ⟨i, hir⟩)) * 2 ^ (U ⟨i, hir⟩ - U ⟨k, hkr⟩) := by
                      rw [pow_add]; ring
            have h2 : 2 ^ (U ⟨k, hkr⟩) * 3 ^ (V ⟨k, hkr⟩) =
                (2 ^ (U ⟨k, hkr⟩) * 3 ^ (V ⟨i, hir⟩)) * 3 ^ (V ⟨k, hkr⟩ - V ⟨i, hir⟩) := by
              have hadd : V ⟨i, hir⟩ + (V ⟨k, hkr⟩ - V ⟨i, hir⟩) = V ⟨k, hkr⟩ := by omega
              calc 2 ^ (U ⟨k, hkr⟩) * 3 ^ (V ⟨k, hkr⟩)
                  = 2 ^ (U ⟨k, hkr⟩) * 3 ^ (V ⟨i, hir⟩ + (V ⟨k, hkr⟩ - V ⟨i, hir⟩)) := by rw [hadd]
                _ = (2 ^ (U ⟨k, hkr⟩) * 3 ^ (V ⟨i, hir⟩)) * 3 ^ (V ⟨k, hkr⟩ - V ⟨i, hir⟩) := by
                      rw [pow_add]; ring
            rw [h1, h2, Nat.gcd_mul_left]
            have hcop : Nat.Coprime (2 ^ (U ⟨i, hir⟩ - U ⟨k, hkr⟩)) (3 ^ (V ⟨k, hkr⟩ - V ⟨i, hir⟩)) :=
              ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
            rw [hcop.gcd_eq_one, mul_one]
          rw [hgcd_eq] at hle
          exact_mod_cast hle
        have hV_inj_range : Set.InjOn (fun i : ℕ => if h : i < r then V ⟨i, h⟩ else 0)
            (Finset.range k : Set ℕ) := by
          intro i₁ hi₁ i₂ hi₂ heq
          have h1 : i₁ < r := lt_trans (Finset.mem_range.mp hi₁) hkr
          have h2 : i₂ < r := lt_trans (Finset.mem_range.mp hi₂) hkr
          simp only [dif_pos h1, dif_pos h2] at heq
          exact congrArg Fin.val (Vemb.injective heq)
        have hsum_V : (∑ i ∈ Finset.range k, ((3 ^ (if h : i < r then V ⟨i, h⟩ else 0) : ℕ) : ℚ)) ≤
            (3 : ℚ) / 2 * ((3 ^ (V ⟨k - 1, by omega⟩) : ℕ) : ℚ) := by
          rw [← Finset.sum_image (f := fun b => ((3 ^ b : ℕ) : ℚ)) hV_inj_range]
          exact sum_three_pow_le (by
            intro b hb
            rcases Finset.mem_image.mp hb with ⟨i, hi, rfl⟩
            have hik : i < k := Finset.mem_range.mp hi
            have hir : i < r := lt_trans hik hkr
            rw [dif_pos hir]
            have hle : (⟨i, hir⟩ : Fin r) ≤ ⟨k - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
            exact Vemb.monotone hle)
        calc
          ∑ i ∈ Finset.range k, (((C i ∩ C k).card : ℕ) : ℚ)
              ≤ ∑ i ∈ Finset.range k, ((2 ^ (U ⟨k, hkr⟩) : ℕ) : ℚ) *
                  ((3 ^ (if h : i < r then V ⟨i, h⟩ else 0) : ℕ) : ℚ) := by
                apply Finset.sum_le_sum
                intro i hi
                have hir : i < r := lt_trans (Finset.mem_range.mp hi) hkr
                rw [dif_pos hir]
                exact hpair i hi
          _ = ((2 ^ (U ⟨k, hkr⟩) : ℕ) : ℚ) *
                ∑ i ∈ Finset.range k, ((3 ^ (if h : i < r then V ⟨i, h⟩ else 0) : ℕ) : ℚ) := by
                rw [Finset.mul_sum]
          _ ≤ ((2 ^ (U ⟨k, hkr⟩) : ℕ) : ℚ) *
                ((3 : ℚ) / 2 * ((3 ^ (V ⟨k - 1, by omega⟩) : ℕ) : ℚ)) :=
                mul_le_mul_of_nonneg_left hsum_V (by positivity)
          _ = (3 : ℚ) / 2 * ((2 ^ (U ⟨k, hkr⟩) * 3 ^ (V ⟨k - 1, by omega⟩) : ℕ) : ℚ) := by
                push_cast; ring
      · have hk0 : k = 0 := by omega
        subst hk0; simp
    rw [hS_eq]
    linarith
  linarith

/-- **Vanishing Root-of-Unity Sum Lemma:**
If `D` is coprime to `6` and `∑_{j ∈ t} z_j = 0` for a nonempty family of `D`-th roots of unity
in `ℂ`, then `5 ≤ t.card`. -/
theorem vanishing_root_sum_ge_five {ι : Type*} {D : ℕ} (hcop : D.Coprime 6)
    (t : Finset ι) (ht : t.Nonempty) (z : ι → ℂ)
    (hroot : ∀ j ∈ t, (z j) ^ D = 1) (hsum : ∑ j ∈ t, z j = 0) :
    5 ≤ t.card := by
  classical
  have hD_pos : 0 < D := by
    by_contra h0
    have hDz : D = 0 := by omega
    rw [hDz] at hcop; norm_num at hcop
  have hD_odd : Odd D := by
    have h2 : ¬ 2 ∣ D := fun hd => by
      have : 2 ∣ Nat.gcd D 6 := Nat.dvd_gcd hd (by decide)
      rw [hcop.gcd_eq_one] at this; omega
    exact Nat.odd_iff.mpr (by omega)
  have hD_cop3 : D.Coprime 3 := Nat.Coprime.coprime_dvd_right (by decide : 3 ∣ 6) hcop
  have hne0 : ∀ w : ℂ, w ^ D = 1 → w ≠ 0 := fun w hw h0 => by
    rw [h0, zero_pow (ne_of_gt hD_pos)] at hw; norm_num at hw
  have hstar_inv : ∀ w : ℂ, w ^ D = 1 → starRingEnd ℂ w = w⁻¹ := by
    intro w hw
    have hnsq_pow : (Complex.normSq w) ^ D = 1 := by
      rw [← map_pow, hw, map_one]
    have hnsq_one : Complex.normSq w = 1 :=
      (pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg w) (ne_of_gt hD_pos)).mp hnsq_pow
    have hmul : w * starRingEnd ℂ w = 1 := by
      rw [Complex.mul_conj, hnsq_one, Complex.ofReal_one]
    exact eq_inv_of_mul_eq_one_right hmul
  have hno_pair : ∀ w₁ w₂ : ℂ, w₁ ^ D = 1 → w₂ ^ D = 1 → w₁ + w₂ ≠ 0 := by
    intro w₁ w₂ h1 h2 hadd
    have hneg : w₂ = -w₁ := eq_neg_of_add_eq_zero_right hadd
    have hpow : (-1 : ℂ) ^ D = 1 := by
      have hEq : w₂ ^ D = (-w₁) ^ D := congrArg (· ^ D) hneg
      rw [h2, neg_eq_neg_one_mul, mul_pow, h1, mul_one] at hEq
      exact hEq.symm
    rw [hD_odd.neg_one_pow] at hpow
    norm_num at hpow
  by_contra hlt5
  have hcard_pos : 0 < t.card := Finset.card_pos.mpr ht
  have hcases : t.card = 1 ∨ t.card = 2 ∨ t.card = 3 ∨ t.card = 4 := by omega
  rcases hcases with h1 | h2 | h3 | h4
  · rcases Finset.card_eq_one.mp h1 with ⟨a, ht_eq⟩
    rw [ht_eq] at hroot hsum
    rw [Finset.sum_singleton] at hsum
    exact hne0 (z a) (hroot a (Finset.mem_singleton_self a)) hsum
  · rcases Finset.card_eq_two.mp h2 with ⟨a, b, hab, ht_eq⟩
    rw [ht_eq] at hroot hsum
    rw [Finset.sum_pair hab] at hsum
    exact hno_pair (z a) (z b) (hroot a (by simp)) (hroot b (by simp)) hsum
  · rcases Finset.card_eq_three.mp h3 with ⟨a, b, c, hab, hac, hbc, ht_eq⟩
    rw [ht_eq] at hroot hsum
    have hsum3 : z a + z b + z c = 0 := by
      rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc] at hsum; linear_combination hsum
    have ha := hroot a (by simp)
    have hb := hroot b (by simp)
    have hc := hroot c (by simp)
    have hza_ne : z a ≠ 0 := hne0 (z a) ha
    let u : ℂ := z b * (z a)⁻¹
    let v : ℂ := z c * (z a)⁻¹
    have huD : u ^ D = 1 := by simp only [u, mul_pow, inv_pow, ha, hb, inv_one, mul_one]
    have hvD : v ^ D = 1 := by simp only [v, mul_pow, inv_pow, ha, hc, inv_one, mul_one]
    have hu_ne : u ≠ 0 := hne0 u huD
    have hv_ne : v ≠ 0 := hne0 v hvD
    have h1uv : 1 + u + v = 0 := by
      have hmul := congrArg (· * (z a)⁻¹) hsum3
      simp only [zero_mul, add_mul, mul_inv_cancel₀ hza_ne] at hmul
      exact hmul
    have hv_eq : v = -(1 + u) := by linear_combination h1uv
    have hv_inv : v⁻¹ = -(1 + u⁻¹) := by
      rw [← hstar_inv v hvD, hv_eq, map_neg, map_add, map_one, hstar_inv u huD]
    have hprod : (1 + u) * (1 + u⁻¹) = 1 := by
      calc (1 + u) * (1 + u⁻¹) = (-(1 + u)) * (-(1 + u⁻¹)) := by ring
        _ = v * v⁻¹ := by rw [← hv_eq, ← hv_inv]
        _ = 1 := mul_inv_cancel₀ hv_ne
    have hquad : u ^ 2 + u + 1 = 0 := by
      have hmul : ((1 + u) * (1 + u⁻¹)) * u = 1 * u := congrArg (· * u) hprod
      have hsimp : (1 + u) * (1 + u⁻¹) * u = u ^ 2 + 2 * u + 1 := by field_simp [hu_ne]; ring
      rw [hsimp, one_mul] at hmul
      linear_combination hmul
    have hu3 : u ^ 3 = 1 := by linear_combination (u - 1) * hquad
    have hu_ne1 : u ≠ 1 := by
      intro h1; rw [h1] at hquad; norm_num at hquad
    have hbez : (1 : ℤ) = (D : ℤ) * Nat.gcdA D 3 + (3 : ℤ) * Nat.gcdB D 3 := by
      have := Nat.gcd_eq_gcd_ab D 3
      rw [hD_cop3.gcd_eq_one] at this; exact_mod_cast this
    have hu1 : u = 1 := by
      calc u = u ^ (1 : ℤ) := (zpow_one u).symm
        _ = u ^ ((D : ℤ) * Nat.gcdA D 3 + (3 : ℤ) * Nat.gcdB D 3) := by rw [← hbez]
        _ = u ^ ((D : ℤ) * Nat.gcdA D 3) * u ^ ((3 : ℤ) * Nat.gcdB D 3) := zpow_add₀ hu_ne _ _
        _ = (u ^ (D : ℤ)) ^ (Nat.gcdA D 3) * (u ^ (3 : ℤ)) ^ (Nat.gcdB D 3) := by
              rw [zpow_mul, zpow_mul]
        _ = (u ^ D) ^ (Nat.gcdA D 3) * (u ^ 3) ^ (Nat.gcdB D 3) := by
              rw [zpow_natCast, zpow_ofNat]
        _ = 1 := by rw [huD, hu3, one_zpow, one_zpow, mul_one]
    exact hu_ne1 hu1
  · obtain ⟨a, ha⟩ := ht
    have hcard3 : (t.erase a).card = 3 := by rw [Finset.card_erase_of_mem ha, h4]
    rcases Finset.card_eq_three.mp hcard3 with ⟨b, c, d, hbc, hbd, hcd, herase⟩
    have ht_eq : t = {a, b, c, d} := by
      rw [← Finset.insert_erase ha, herase]
    have hab : a ≠ b := fun h => by
      have hb' : b ∈ t.erase a := by rw [herase]; simp
      exact (Finset.mem_erase.mp hb').1 h.symm
    have hac : a ≠ c := fun h => by
      have hc' : c ∈ t.erase a := by rw [herase]; simp
      exact (Finset.mem_erase.mp hc').1 h.symm
    have had : a ≠ d := fun h => by
      have hd' : d ∈ t.erase a := by rw [herase]; simp
      exact (Finset.mem_erase.mp hd').1 h.symm
    rw [ht_eq] at hroot hsum
    have haD := hroot a (by simp)
    have hbD := hroot b (by simp)
    have hcD := hroot c (by simp)
    have hdD := hroot d (by simp)
    have he1 : z a + z b + z c + z d = 0 := by
      rw [Finset.sum_insert (by simp [hab, hac, had]),
          Finset.sum_insert (by simp [hbc, hbd]),
          Finset.sum_pair hcd] at hsum
      linear_combination hsum
    have hinv_sum : (z a)⁻¹ + (z b)⁻¹ + (z c)⁻¹ + (z d)⁻¹ = 0 := by
      have hconj := congrArg (starRingEnd ℂ) he1
      simp only [map_add, map_zero, hstar_inv _ haD, hstar_inv _ hbD, hstar_inv _ hcD, hstar_inv _ hdD] at hconj
      exact hconj
    have he3 : z b * z c * z d + z a * z c * z d + z a * z b * z d + z a * z b * z c = 0 := by
      have hmul : ((z a)⁻¹ + (z b)⁻¹ + (z c)⁻¹ + (z d)⁻¹) * (z a * z b * z c * z d) =
          0 * (z a * z b * z c * z d) := congrArg (· * (z a * z b * z c * z d)) hinv_sum
      have hna := hne0 _ haD; have hnb := hne0 _ hbD; have hnc := hne0 _ hcD; have hnd := hne0 _ hdD
      have hsimp : ((z a)⁻¹ + (z b)⁻¹ + (z c)⁻¹ + (z d)⁻¹) * (z a * z b * z c * z d) =
          z b * z c * z d + z a * z c * z d + z a * z b * z d + z a * z b * z c := by
        field_simp [hna, hnb, hnc, hnd]
      rw [hsimp, zero_mul] at hmul; exact hmul
    have hfac : (z a + z b) * (z a + z c) * (z a + z d) = 0 := by
      linear_combination (z a) ^ 2 * he1 + he3
    rcases mul_eq_zero.mp hfac with h12 | h3'
    · rcases mul_eq_zero.mp h12 with h1' | h2'
      · exact hno_pair (z a) (z b) haD hbD h1'
      · exact hno_pair (z a) (z c) haD hcD h2'
    · exact hno_pair (z a) (z d) haD hdD h3'

/-- Every subgroup of a direct product of coprime-order finite groups splits as a direct product. -/
theorem subgroup_eq_prod_of_coprime {A B : Type*} [Group A] [Finite A] [Group B] [Finite B]
    (hcop : (Nat.card A).Coprime (Nat.card B)) (H : Subgroup (A × B)) :
    H = (H.map (MonoidHom.fst A B)).prod (H.map (MonoidHom.snd A B)) := by
  have hbez : (1 : ℤ) = (Nat.card B : ℤ) * Nat.gcdA (Nat.card B) (Nat.card A) +
      (Nat.card A : ℤ) * Nat.gcdB (Nat.card B) (Nat.card A) := by
    have := Nat.gcd_eq_gcd_ab (Nat.card B) (Nat.card A)
    rw [hcop.symm.gcd_eq_one] at this; exact_mod_cast this
  have hbez2 : (1 : ℤ) = (Nat.card A : ℤ) * Nat.gcdA (Nat.card A) (Nat.card B) +
      (Nat.card B : ℤ) * Nat.gcdB (Nat.card A) (Nat.card B) := by
    have := Nat.gcd_eq_gcd_ab (Nat.card A) (Nat.card B)
    rw [hcop.gcd_eq_one] at this; exact_mod_cast this
  ext ⟨a, b⟩
  simp only [Subgroup.mem_prod, Subgroup.mem_map, MonoidHom.coe_fst, MonoidHom.coe_snd]
  constructor
  · intro h
    exact ⟨⟨(a, b), h, rfl⟩, ⟨(a, b), h, rfl⟩⟩
  · rintro ⟨⟨⟨a₁, b₁⟩, h₁, rfl⟩, ⟨⟨a₂, b₂⟩, h₂, rfl⟩⟩
    have ha1 : (a₁, (1 : B)) ∈ H := by
      have hpow : ((a₁, b₁) : A × B) ^ ((Nat.card B : ℤ) * Nat.gcdA (Nat.card B) (Nat.card A)) ∈ H :=
        H.zpow_mem h₁ _
      have heq : ((a₁, b₁) : A × B) ^ ((Nat.card B : ℤ) * Nat.gcdA (Nat.card B) (Nat.card A)) =
          (a₁, 1) := by
        ext
        · change a₁ ^ ((Nat.card B : ℤ) * Nat.gcdA (Nat.card B) (Nat.card A)) = a₁
          have hA : a₁ ^ (Nat.card A : ℤ) = 1 := by rw [zpow_natCast]; exact pow_natCard_eq_one a₁
          calc a₁ ^ ((Nat.card B : ℤ) * Nat.gcdA (Nat.card B) (Nat.card A))
              = a₁ ^ ((Nat.card B : ℤ) * Nat.gcdA (Nat.card B) (Nat.card A)) *
                  (a₁ ^ (Nat.card A : ℤ)) ^ (Nat.gcdB (Nat.card B) (Nat.card A)) := by
                    rw [hA, one_zpow, mul_one]
            _ = a₁ ^ ((Nat.card B : ℤ) * Nat.gcdA (Nat.card B) (Nat.card A) +
                  (Nat.card A : ℤ) * Nat.gcdB (Nat.card B) (Nat.card A)) := by
                    rw [← zpow_mul, ← zpow_add]
            _ = a₁ ^ (1 : ℤ) := by rw [← hbez]
            _ = a₁ := zpow_one a₁
        · change b₁ ^ ((Nat.card B : ℤ) * Nat.gcdA (Nat.card B) (Nat.card A)) = 1
          rw [zpow_mul, zpow_natCast, pow_natCard_eq_one b₁, one_zpow]
      rwa [heq] at hpow
    have hb2 : ((1 : A), b₂) ∈ H := by
      have hpow : ((a₂, b₂) : A × B) ^ ((Nat.card A : ℤ) * Nat.gcdA (Nat.card A) (Nat.card B)) ∈ H :=
        H.zpow_mem h₂ _
      have heq : ((a₂, b₂) : A × B) ^ ((Nat.card A : ℤ) * Nat.gcdA (Nat.card A) (Nat.card B)) =
          (1, b₂) := by
        ext
        · change a₂ ^ ((Nat.card A : ℤ) * Nat.gcdA (Nat.card A) (Nat.card B)) = 1
          rw [zpow_mul, zpow_natCast, pow_natCard_eq_one a₂, one_zpow]
        · change b₂ ^ ((Nat.card A : ℤ) * Nat.gcdA (Nat.card A) (Nat.card B)) = b₂
          have hB : b₂ ^ (Nat.card B : ℤ) = 1 := by rw [zpow_natCast]; exact pow_natCard_eq_one b₂
          calc b₂ ^ ((Nat.card A : ℤ) * Nat.gcdA (Nat.card A) (Nat.card B))
              = b₂ ^ ((Nat.card A : ℤ) * Nat.gcdA (Nat.card A) (Nat.card B)) *
                  (b₂ ^ (Nat.card B : ℤ)) ^ (Nat.gcdB (Nat.card A) (Nat.card B)) := by
                    rw [hB, one_zpow, mul_one]
            _ = b₂ ^ ((Nat.card A : ℤ) * Nat.gcdA (Nat.card A) (Nat.card B) +
                  (Nat.card B : ℤ) * Nat.gcdB (Nat.card A) (Nat.card B)) := by
                    rw [← zpow_mul, ← zpow_add]
            _ = b₂ ^ (1 : ℤ) := by rw [← hbez2]
            _ = b₂ := zpow_one b₂
      rwa [heq] at hpow
    have hmul : (a₁, (1 : B)) * ((1 : A), b₂) = (a₁, b₂) := by ext <;> simp
    rw [← hmul]
    exact H.mul_mem ha1 hb2

/-- Product of a `{2, 3}`-group satisfying HS with ANY finite cyclic group of order coprime to `6`
satisfies the Herzog–Schönheim Conjecture (character orthogonality + `vanishing_root_sum_ge_five`
+ `two_three_coset_union_lt_four`). -/
theorem satisfiesHS_prod_cyclic_coprime_six.{u, w, v}
    {B : Type u} [Group B] [Finite B]
    (h23 : ∀ p ∈ (Nat.card B).primeFactors, p = 2 ∨ p = 3)
    (hB : SatisfiesHS.{u, v} B)
    {C : Type w} [Group C] [Finite C] [IsCyclic C]
    (hC_cop : (Nat.card C).Coprime 6) :
    SatisfiesHS.{max u w, v} (B × C) := by
  classical
  haveI : Fintype B := Fintype.ofFinite B
  haveI : Fintype C := Fintype.ofFinite C
  have hcopBC : (Nat.card B).Coprime (Nat.card C) := by
    refine Nat.coprime_of_dvd (fun p hp hpB hpC => ?_)
    have hmem : p ∈ (Nat.card B).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hpB, ne_of_gt (Nat.card_pos (α := B))⟩
    have h6 : p ∣ 6 := by rcases h23 p hmem with rfl | rfl <;> decide
    have h1 : p ∣ Nat.gcd (Nat.card C) 6 := Nat.dvd_gcd hpC h6
    rw [hC_cop.gcd_eq_one] at h1
    exact hp.ne_one (Nat.eq_one_of_dvd_one h1)
  intro ι _ P hcard
  by_contra hdistinct
  push_neg at hdistinct
  let M (i : ι) : Subgroup B := (P.parts i).map (MonoidHom.fst B C)
  let K (i : ι) : Subgroup C := (P.parts i).map (MonoidHom.snd B C)
  have hsplit : ∀ i : ι, P.parts i = (M i).prod (K i) := fun i =>
    subgroup_eq_prod_of_coprime hcopBC (P.parts i)
  let u (i : ι) : B := (P.reps i).1
  let v (i : ι) : C := (P.reps i).2
  have hidx_mul : ∀ i : ι, (P.parts i).index = (M i).index * (K i).index := by
    intro i
    have hcard_i : Nat.card (P.parts i) = Nat.card (M i) * Nat.card (K i) := by
      rw [hsplit i, ← Nat.card_prod (M i) (K i)]
      exact Nat.card_congr (Equiv.mk
        (fun x : (M i).prod (K i) => ((⟨x.1.1, x.2.1⟩ : M i), (⟨x.1.2, x.2.2⟩ : K i)))
        (fun y : M i × K i => (⟨(y.1.1, y.2.1), ⟨y.1.2, y.2.2⟩⟩ : (M i).prod (K i)))
        (fun _ => rfl) (fun _ => rfl))
    have hmul1 := Subgroup.index_mul_card (P.parts i)
    have hmul2 := Subgroup.index_mul_card (M i)
    have hmul3 := Subgroup.index_mul_card (K i)
    have hBC : Nat.card (B × C) = Nat.card B * Nat.card C := Nat.card_prod B C
    have hpos : 0 < Nat.card (M i) * Nat.card (K i) :=
      Nat.mul_pos (Nat.card_pos (α := M i)) (Nat.card_pos (α := K i))
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc (P.parts i).index * (Nat.card (M i) * Nat.card (K i))
        = (P.parts i).index * Nat.card (P.parts i) := by rw [hcard_i]
      _ = Nat.card (B × C) := hmul1
      _ = Nat.card B * Nat.card C := hBC
      _ = ((M i).index * Nat.card (M i)) * ((K i).index * Nat.card (K i)) := by rw [hmul2, hmul3]
      _ = ((M i).index * (K i).index) * (Nat.card (M i) * Nat.card (K i)) := by ring
  have hι_ne : (Finset.univ : Finset ι).Nonempty :=
    Fintype.card_pos_iff.mp (by omega) |> fun ⟨i⟩ => ⟨i, Finset.mem_univ i⟩
  obtain ⟨imax, _, himax_max⟩ := Finset.exists_max_image Finset.univ (fun i => (K i).index) hι_ne
  let D : ℕ := (K imax).index
  by_cases hD1 : D ≤ 1
  · have hK_top : ∀ i : ι, K i = ⊤ := fun i =>
      Subgroup.index_eq_one.mp (by
        have hpos : 0 < (K i).index := Subgroup.index_ne_zero_of_finite.bot_lt
        have hle : (K i).index ≤ D := himax_max i (Finset.mem_univ i)
        omega)
    let PB : ExactCovering B ι :=
      { parts := M
        reps := u
        disjoint := by
          intro i _ j _ hij
          rw [Function.onFun, Set.disjoint_left]
          intro b hbi hbj
          rcases hbi with ⟨m₁, hm₁, rfl⟩
          rcases hbj with ⟨m₂, hm₂, hm₂_eq⟩
          change u j * m₂ = u i * m₁ at hm₂_eq
          have h1 : (u i * m₁, (1 : C)) ∈ P.reps i • (P.parts i : Set (B × C)) := by
            refine ⟨(m₁, (v i)⁻¹), ?_, by ext <;> simp [u, v]⟩
            rw [hsplit i]; exact ⟨hm₁, by rw [hK_top i]; trivial⟩
          have h2 : (u i * m₁, (1 : C)) ∈ P.reps j • (P.parts j : Set (B × C)) := by
            refine ⟨(m₂, (v j)⁻¹), ?_, ?_⟩
            · rw [hsplit j]; exact ⟨hm₂, by rw [hK_top j]; trivial⟩
            · exact Prod.ext hm₂_eq (by simp [v])
          exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ i) (Set.mem_univ j) hij) h1 h2
        covers := by
          ext b; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
          have hcov : (b, (1 : C)) ∈ ⋃ i, P.reps i • (P.parts i : Set (B × C)) := by
            rw [P.covers]; trivial
          rcases Set.mem_iUnion.mp hcov with ⟨i, ⟨m, k⟩, hmk, hbc⟩
          rw [hsplit i] at hmk
          exact ⟨i, m, hmk.1, congrArg Prod.fst hbc⟩ }
    obtain ⟨i, j, hij, heq⟩ := hB ι PB hcard
    exact hdistinct i j hij (by
      rw [hidx_mul i, hidx_mul j, hK_top i, hK_top j, Subgroup.index_top, mul_one, mul_one]; exact heq)
  · have hD_gt1 : 1 < D := by omega
    have hD_dvd : D ∣ Nat.card C := ⟨Nat.card (K imax), (Subgroup.index_mul_card (K imax)).symm⟩
    have hD_cop6 : D.Coprime 6 := Nat.Coprime.coprime_dvd_left hD_dvd hC_cop
    -- Construct character χ : C →* ℂ of exact order D
    obtain ⟨g, hg⟩ := ‹IsCyclic C›.exists_generator
    have hord_g : orderOf g = Nat.card C := by
      rw [← Nat.card_zpowers]
      have htop : Subgroup.zpowers g = ⊤ := by ext x; simp [hg x]
      rw [htop, Subgroup.card_top]
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (D : ℂ))
    have hD_cne : (D : ℂ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
    have hζD : ζ ^ D = 1 := by
      simp only [ζ, ← Complex.exp_nat_mul]
      have harg : (D : ℂ) * (2 * ↑Real.pi * Complex.I / (D : ℂ)) = 2 * ↑Real.pi * Complex.I := by
        field_simp [hD_cne]
      rw [harg, Complex.exp_two_pi_mul_I]
    have hζ_ne1 : ∀ d : ℕ, 0 < d → d < D → ζ ^ d ≠ 1 := by
      intro d hd0 hdlt h1
      simp only [ζ, ← Complex.exp_nat_mul] at h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      have h2pi_ne : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hmul : ((d : ℂ) / (D : ℂ)) * (2 * ↑Real.pi * Complex.I) =
          (n : ℂ) * (2 * ↑Real.pi * Complex.I) := by
        calc ((d : ℂ) / (D : ℂ)) * (2 * ↑Real.pi * Complex.I)
            = (d : ℂ) * (2 * ↑Real.pi * Complex.I / (D : ℂ)) := by ring
          _ = (n : ℂ) * (2 * ↑Real.pi * Complex.I) := hn
      have hq : (d : ℂ) / (D : ℂ) = (n : ℂ) := mul_right_cancel₀ h2pi_ne hmul
      have hdn : (d : ℂ) = (n : ℂ) * (D : ℂ) := (div_eq_iff hD_cne).mp hq
      have hdn_z : (d : ℤ) = n * (D : ℤ) := by exact_mod_cast hdn
      have hpos_n : 0 < n := by nlinarith
      have hge : (D : ℤ) ≤ (d : ℤ) := by nlinarith
      omega
    let φ : Multiplicative ℤ →* C :=
      { toFun := fun n => g ^ (Multiplicative.toAdd n)
        map_one' := by simp
        map_mul' := fun x y => by simp [zpow_add] }
    have hφ_surj : Function.Surjective φ := fun c => by
      rcases hg c with ⟨n, rfl⟩; exact ⟨Multiplicative.ofAdd n, rfl⟩
    let ψ : Multiplicative ℤ →* ℂ :=
      { toFun := fun n => ζ ^ (Multiplicative.toAdd n)
        map_one' := by simp
        map_mul' := fun x y => by simp [zpow_add₀ (by intro h; rw [h, zero_pow (by omega)] at hζD; norm_num at hζD : ζ ≠ 0)] }
    have hker_le : φ.ker ≤ ψ.ker := by
      intro x hx
      rw [MonoidHom.mem_ker] at hx ⊢
      have hdvd_m : (Nat.card C : ℤ) ∣ Multiplicative.toAdd x := by
        rw [← hord_g]; exact orderOf_dvd_iff_zpow_eq_one.mpr hx
      have hdvd_D : (D : ℤ) ∣ Multiplicative.toAdd x :=
        dvd_trans (Int.ofNat_dvd.mpr hD_dvd) hdvd_m
      rcases hdvd_D with ⟨q, hq⟩
      change ζ ^ (Multiplicative.toAdd x) = 1
      rw [hq, zpow_mul, zpow_natCast, hζD, one_zpow]
    let χ : C →* ℂ :=
      (QuotientGroup.lift φ.ker ψ hker_le).comp
        (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).symm.toMonoidHom
    have hχ_g : ∀ n : ℤ, χ (g ^ n) = ζ ^ n := by
      intro n
      have h1 : (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).symm (g ^ n) =
          QuotientGroup.mk (Multiplicative.ofAdd n) := by
        apply (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).injective
        rw [MulEquiv.apply_symm_apply]; rfl
      change QuotientGroup.lift φ.ker ψ hker_le
        ((QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).symm (g ^ n)) = ζ ^ n
      rw [h1]; rfl
    have hχ_powD : ∀ c : C, (χ c) ^ D = 1 := by
      intro c
      rcases hg c with ⟨n, rfl⟩
      rw [hχ_g n, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζD, one_zpow]
    -- Character sum over subgroup K i: vanishes if [C : K i] < D, equals |K i| if [C : K i] = D
    have hC_comm : ∀ x y : C, x * y = y * x := fun x y => by
      rcases hg x with ⟨a, rfl⟩; rcases hg y with ⟨b, rfl⟩
      rw [← zpow_add, ← zpow_add, add_comm]
    haveI : ∀ i : ι, (K i).Normal := fun i =>
      ⟨fun x hx y => by rw [hC_comm y x]; simpa using hx⟩
    have hsum_sub_zero : ∀ i : ι, (K i).index < D →
        (∑ c ∈ Finset.univ.filter (· ∈ K i), χ c) = 0 := by
      intro i hlt
      have hd_pos : 0 < (K i).index := Subgroup.index_ne_zero_of_finite.bot_lt
      have hmemK : g ^ (K i).index ∈ K i := by
        have hq : (QuotientGroup.mk' (K i) g) ^ (K i).index = 1 := by
          have := pow_natCard_eq_one (QuotientGroup.mk' (K i) g)
          rwa [← Subgroup.index_eq_card] at this
        rw [← map_pow] at hq
        exact (QuotientGroup.eq_one_iff _).mp hq
      have hχ_ne : χ (g ^ (K i).index) ≠ 1 := by
        rw [← zpow_natCast, hχ_g, zpow_natCast]
        exact hζ_ne1 (K i).index hd_pos hlt
      have hshift : χ (g ^ (K i).index) * (∑ c ∈ Finset.univ.filter (· ∈ K i), χ c) =
          ∑ c ∈ Finset.univ.filter (· ∈ K i), χ c := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun c _ => g ^ (K i).index * c) ?_ ?_ ?_ ?_
        · intro c hc; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (K i).mul_mem hmemK (Finset.mem_filter.mp hc).2⟩
        · intro c₁ _ c₂ _ heq; exact mul_left_cancel heq
        · intro c hc
          refine ⟨(g ^ (K i).index)⁻¹ * c, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (K i).mul_mem ((K i).inv_mem hmemK) (Finset.mem_filter.mp hc).2⟩, by group⟩
        · intro c _; exact (map_mul χ _ c).symm
      have hmul0 : (χ (g ^ (K i).index) - 1) * (∑ c ∈ Finset.univ.filter (· ∈ K i), χ c) = 0 := by
        linear_combination hshift
      exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hχ_ne)
    have hsum_sub_eq : ∀ i : ι, (K i).index = D →
        (∑ c ∈ Finset.univ.filter (· ∈ K i), χ c) = (Nat.card (K i) : ℂ) := by
      intro i hEq
      have htriv : ∀ c ∈ Finset.univ.filter (· ∈ K i), χ c = 1 := by
        intro c hc
        have hcK : c ∈ K i := (Finset.mem_filter.mp hc).2
        rcases hg c with ⟨n, rfl⟩
        have hpow_one : (g ^ n) ^ (Nat.card (K i)) = 1 := by
          have : (⟨g ^ n, hcK⟩ : K i) ^ (Nat.card (K i)) = 1 := pow_natCard_eq_one _
          exact congrArg Subtype.val this
        have hdvd_m : (Nat.card C : ℤ) ∣ n * (Nat.card (K i) : ℤ) := by
          rw [← hord_g]
          exact orderOf_dvd_iff_zpow_eq_one.mpr (by rw [zpow_mul, zpow_natCast]; exact hpow_one)
        have hmulC : (Nat.card C : ℤ) = (D : ℤ) * (Nat.card (K i) : ℤ) := by
          have := Subgroup.index_mul_card (K i); rw [hEq] at this; exact_mod_cast this.symm
        rw [hmulC] at hdvd_m
        have hdvd_D : (D : ℤ) ∣ n :=
          (mul_dvd_mul_iff_right (by exact_mod_cast ne_of_gt (Nat.card_pos (α := K i)) :
            (Nat.card (K i) : ℤ) ≠ 0)).mp hdvd_m
        rcases hdvd_D with ⟨q, rfl⟩
        rw [hχ_g, zpow_mul, zpow_natCast, hζD, one_zpow]
      rw [Finset.sum_congr rfl htriv, Finset.sum_const, nsmul_eq_mul, mul_one,
          Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hsum_univ_zero : (∑ c : C, χ c) = 0 := by
      have hχg_ne : χ g ≠ 1 := by
        have := hχ_g 1; rw [zpow_one, zpow_one] at this; rw [this]
        have := hζ_ne1 1 (by decide) hD_gt1; rwa [pow_one] at this
      have hshift : χ g * (∑ c : C, χ c) = ∑ c : C, χ c := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun c _ => g * c) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => mul_left_cancel h) (fun c _ => ⟨g⁻¹ * c, Finset.mem_univ _, by group⟩)
          (fun c _ => (map_mul χ g c).symm)
      exact (mul_eq_zero.mp (by linear_combination hshift : (χ g - 1) * ∑ c : C, χ c = 0)).resolve_left
        (sub_ne_zero.mpr hχg_ne)
    -- Apply character orthogonality on every fiber {x} × C
    let J : Finset ι := Finset.univ.filter (fun i => (K i).index = D)
    have hJ_ne : J.Nonempty := ⟨imax, Finset.mem_filter.mpr ⟨Finset.mem_univ imax, rfl⟩⟩
    let W : Finset B := J.biUnion (fun j => (Finset.univ.filter (· ∈ M j)).image (u j * ·))
    have hinj_J : Set.InjOn (fun j => Nat.card (M j)) (J : Set ι) := by
      intro j₁ hj₁ j₂ hj₂ hceq
      dsimp only at hceq
      by_contra hne
      have hK₁ : (K j₁).index = D := (Finset.mem_filter.mp hj₁).2
      have hK₂ : (K j₂).index = D := (Finset.mem_filter.mp hj₂).2
      have hm1 := Subgroup.index_mul_card (M j₁)
      have hm2 := Subgroup.index_mul_card (M j₂)
      have hM_eq : (M j₁).index = (M j₂).index :=
        Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := M j₁)) (by rw [hm1, ← hm2, hceq])
      exact hdistinct j₁ j₂ hne (by rw [hidx_mul j₁, hidx_mul j₂, hK₁, hK₂, hM_eq])
    have hcov_ge5 : ∀ x ∈ W,
        5 ≤ (J.filter (fun j => x ∈ (Finset.univ.filter (· ∈ M j)).image (u j * ·))).card := by
      intro x hx
      let hitAll : Finset ι :=
        Finset.univ.filter (fun i => x ∈ (Finset.univ.filter (· ∈ M i)).image (u i * ·))
      have hpartC : (Finset.univ : Finset C) =
          hitAll.biUnion (fun i => (Finset.univ.filter (· ∈ K i)).image (v i * ·)) := by
        ext c
        simp only [Finset.mem_univ, true_iff, Finset.mem_biUnion, hitAll, Finset.mem_filter,
          Finset.mem_image, true_and]
        have hcov : (x, c) ∈ ⋃ i, P.reps i • (P.parts i : Set (B × C)) := by rw [P.covers]; trivial
        rcases Set.mem_iUnion.mp hcov with ⟨i, ⟨m, k⟩, hmk, hxc⟩
        rw [hsplit i] at hmk
        exact ⟨i, ⟨m, hmk.1, congrArg Prod.fst hxc⟩, ⟨k, hmk.2, congrArg Prod.snd hxc⟩⟩
      have hdisjC : Set.PairwiseDisjoint (hitAll : Set ι)
          (fun i => (Finset.univ.filter (· ∈ K i)).image (v i * ·)) := by
        intro i hi j hj hij
        rw [Function.onFun, Finset.disjoint_left]
        intro c hci hcj
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hi).2 with ⟨m₁, hm₁, hm₁_eq⟩
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hj).2 with ⟨m₂, hm₂, hm₂_eq⟩
        rcases Finset.mem_image.mp hci with ⟨k₁, hk₁, hk₁_eq⟩
        rcases Finset.mem_image.mp hcj with ⟨k₂, hk₂, hk₂_eq⟩
        have h1 : (x, c) ∈ P.reps i • (P.parts i : Set (B × C)) :=
          ⟨(m₁, k₁), hsplit i ▸ ⟨(Finset.mem_filter.mp hm₁).2, (Finset.mem_filter.mp hk₁).2⟩,
            Prod.ext hm₁_eq hk₁_eq⟩
        have h2 : (x, c) ∈ P.reps j • (P.parts j : Set (B × C)) :=
          ⟨(m₂, k₂), hsplit j ▸ ⟨(Finset.mem_filter.mp hm₂).2, (Finset.mem_filter.mp hk₂).2⟩,
            Prod.ext hm₂_eq hk₂_eq⟩
        exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ i) (Set.mem_univ j) hij) h1 h2
      have hsum_x : (0 : ℂ) = ∑ i ∈ hitAll,
          χ (v i) * (∑ k ∈ Finset.univ.filter (· ∈ K i), χ k) := by
        have h0 : (0 : ℂ) = ∑ c ∈ (Finset.univ : Finset C), χ c := hsum_univ_zero.symm
        rw [hpartC, Finset.sum_biUnion hdisjC] at h0
        rw [h0]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_image (fun k₁ _ k₂ _ heq => mul_left_cancel heq), Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _; exact map_mul χ (v i) k
      let hitJ : Finset ι := J.filter (fun j => x ∈ (Finset.univ.filter (· ∈ M j)).image (u j * ·))
      have hhitJ_sub : hitJ ⊆ hitAll := fun j hj => by
        simp only [hitJ, hitAll, J, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj.2
      have hcardK_eq : ∀ j ∈ hitJ, Nat.card (K j) = Nat.card C / D := by
        intro j hj
        have hDj : (K j).index = D := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
        have hmul := Subgroup.index_mul_card (K j)
        rw [hDj] at hmul
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < D) (hmul.trans (Nat.mul_div_cancel' hD_dvd).symm)
      have hsum_hitJ : (∑ j ∈ hitJ, χ (v j)) = 0 := by
        have hzero_rest : ∀ i ∈ hitAll, i ∉ hitJ →
            χ (v i) * (∑ k ∈ Finset.univ.filter (· ∈ K i), χ k) = 0 := by
          intro i hi hni
          have hle : (K i).index ≤ D := himax_max i (Finset.mem_univ i)
          have hne : (K i).index ≠ D := by
            intro hEq; apply hni
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hEq⟩,
              (Finset.mem_filter.mp hi).2⟩
          rw [hsum_sub_zero i (by omega), mul_zero]
        have hcollapse : (∑ i ∈ hitAll, χ (v i) * (∑ k ∈ Finset.univ.filter (· ∈ K i), χ k)) =
            ((Nat.card C / D : ℕ) : ℂ) * ∑ j ∈ hitJ, χ (v j) := by
          rw [← Finset.sum_subset hhitJ_sub hzero_rest, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          have hDj : (K j).index = D := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
          rw [hsum_sub_eq j hDj, hcardK_eq j hj, mul_comm]
        rw [hcollapse] at hsum_x
        have hdiv_pos : 0 < Nat.card C / D :=
          Nat.div_pos (Nat.le_of_dvd (Nat.card_pos (α := C)) hD_dvd) (by omega)
        have hdiv_ne : ((Nat.card C / D : ℕ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hdiv_pos
        exact (mul_eq_zero.mp hsum_x.symm).resolve_left hdiv_ne
      have hhitJ_ne : hitJ.Nonempty := by
        rcases Finset.mem_biUnion.mp hx with ⟨j, hjJ, hxj⟩
        exact ⟨j, Finset.mem_filter.mpr ⟨hjJ, hxj⟩⟩
      exact vanishing_root_sum_ge_five hD_cop6 hitJ hhitJ_ne (fun j => χ (v j))
        (fun j _ => hχ_powD (v j)) hsum_hitJ
    have hdouble : (5 : ℚ) * (W.card : ℚ) ≤ ∑ j ∈ J, (Nat.card (M j) : ℚ) := by
      have hnat : 5 * W.card ≤ ∑ j ∈ J, Nat.card (M j) := by
        calc 5 * W.card = ∑ _x ∈ W, 5 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ x ∈ W, (J.filter (fun j => x ∈ (Finset.univ.filter (· ∈ M j)).image (u j * ·))).card :=
                Finset.sum_le_sum hcov_ge5
          _ = ∑ j ∈ J, (W.filter (fun x => x ∈ (Finset.univ.filter (· ∈ M j)).image (u j * ·))).card := by
                simp_rw [Finset.card_filter]; exact Finset.sum_comm
          _ = ∑ j ∈ J, Nat.card (M j) := by
                apply Finset.sum_congr rfl; intro j hj
                have hsub : (Finset.univ.filter (· ∈ M j)).image (u j * ·) ⊆ W :=
                  Finset.subset_biUnion_of_mem (fun k => (Finset.univ.filter (· ∈ M k)).image (u k * ·)) hj
                have heq : W.filter (fun x => x ∈ (Finset.univ.filter (· ∈ M j)).image (u j * ·)) =
                    (Finset.univ.filter (· ∈ M j)).image (u j * ·) := by
                  ext x; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun hx => ⟨hsub hx, hx⟩⟩
                rw [heq, Finset.card_image_of_injective _ (mul_right_injective (u j)),
                    Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact_mod_cast hnat
    have hlt4 := two_three_coset_union_lt_four h23 J hJ_ne u M hinj_J
    rw [card_coset_union_eq_finset] at hlt4
    have hW_pos : (0 : ℚ) < (W.card : ℚ) := by
      obtain ⟨j₀, hj₀⟩ := hJ_ne
      exact_mod_cast Finset.card_pos.mpr ⟨u j₀, Finset.mem_biUnion.mpr
        ⟨j₀, hj₀, Finset.mem_image.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, (M j₀).one_mem⟩, mul_one _⟩⟩⟩
    linarith

-- Explicit 12-element enumeration of A₄ ⊆ S₄ (zero Fintype(S₄) enumeration, millisecond checks!)
private abbrev s4Sw (i j : Fin 4) : Equiv.Perm (Fin 4) := Equiv.swap i j
private def s4_v1 : Equiv.Perm (Fin 4) := s4Sw 0 1 * s4Sw 2 3
private def s4_v2 : Equiv.Perm (Fin 4) := s4Sw 0 2 * s4Sw 1 3
private def s4_v3 : Equiv.Perm (Fin 4) := s4Sw 0 3 * s4Sw 1 2
private def s4_c012 : Equiv.Perm (Fin 4) := s4Sw 0 1 * s4Sw 1 2
private def s4_c021 : Equiv.Perm (Fin 4) := s4Sw 0 2 * s4Sw 2 1
private def s4_c013 : Equiv.Perm (Fin 4) := s4Sw 0 1 * s4Sw 1 3
private def s4_c031 : Equiv.Perm (Fin 4) := s4Sw 0 3 * s4Sw 3 1
private def s4_c023 : Equiv.Perm (Fin 4) := s4Sw 0 2 * s4Sw 2 3
private def s4_c032 : Equiv.Perm (Fin 4) := s4Sw 0 3 * s4Sw 3 2
private def s4_c123 : Equiv.Perm (Fin 4) := s4Sw 1 2 * s4Sw 2 3
private def s4_c132 : Equiv.Perm (Fin 4) := s4Sw 1 3 * s4Sw 3 2

private def a4Elems : Finset (Equiv.Perm (Fin 4)) :=
  {1, s4_v1, s4_v2, s4_v3, s4_c012, s4_c021, s4_c013, s4_c031, s4_c023, s4_c032, s4_c123, s4_c132}

private theorem s4_card : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl

private theorem a4_card : Nat.card (alternatingGroup (Fin 4)) = 12 := by
  have h := Subgroup.card_mul_index (alternatingGroup (Fin 4))
  have hind : (alternatingGroup (Fin 4)).index = 2 := alternatingGroup.index_eq_two
  rw [hind, s4_card] at h; omega

private theorem a4Elems_card : a4Elems.card = 12 := by decide

private theorem a4Elems_sub_A4 : ∀ σ ∈ a4Elems, Equiv.Perm.sign σ = 1 := by
  have h2sw : ∀ a b c d : Fin 4, a ≠ b → c ≠ d → Equiv.Perm.sign (s4Sw a b * s4Sw c d) = 1 := by
    intro a b c d hab hcd
    rw [map_mul, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hcd]; decide
  intro σ hσ
  simp only [a4Elems, Finset.mem_insert, Finset.mem_singleton] at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact map_one _
  · exact h2sw 0 1 2 3 (by decide) (by decide)
  · exact h2sw 0 2 1 3 (by decide) (by decide)
  · exact h2sw 0 3 1 2 (by decide) (by decide)
  · exact h2sw 0 1 1 2 (by decide) (by decide)
  · exact h2sw 0 2 2 1 (by decide) (by decide)
  · exact h2sw 0 1 1 3 (by decide) (by decide)
  · exact h2sw 0 3 3 1 (by decide) (by decide)
  · exact h2sw 0 2 2 3 (by decide) (by decide)
  · exact h2sw 0 3 3 2 (by decide) (by decide)
  · exact h2sw 1 2 2 3 (by decide) (by decide)
  · exact h2sw 1 3 3 2 (by decide) (by decide)

private theorem a4Elems_eq_filter :
    a4Elems = Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => Equiv.Perm.sign σ = 1) := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro σ hσ; exact Finset.mem_filter.mpr ⟨Finset.mem_univ σ, a4Elems_sub_A4 σ hσ⟩
  · have hcard : (Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => Equiv.Perm.sign σ = 1)).card = 12 := by
      have h1 : (Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => Equiv.Perm.sign σ = 1)).card =
          Nat.card (alternatingGroup (Fin 4)) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        refine Finset.card_bij (fun x _ => x) ?_ ?_ ?_
        · intro x hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2⟩
        · intro _ _ _ _ h; exact h
        · intro x hx
          exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2⟩, rfl⟩
      exact h1.trans a4_card
    rw [hcard, a4Elems_card]

private theorem mem_a4Elems_of_sign_one {σ : Equiv.Perm (Fin 4)} (hσ : Equiv.Perm.sign σ = 1) :
    σ ∈ a4Elems := by
  rw [a4Elems_eq_filter]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hσ⟩

private theorem s4_even_prod_two_order3 :
    ∀ σ : Equiv.Perm (Fin 4), Equiv.Perm.sign σ = 1 →
      ∃ x y : Equiv.Perm (Fin 4), x ^ 3 = 1 ∧ y ^ 3 = 1 ∧ σ = x * y := by
  intro σ hσ
  have hm := mem_a4Elems_of_sign_one hσ
  simp only [a4Elems, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, 1, by decide, by decide, by decide⟩
  · exact ⟨s4_c132, s4_c021, by decide, by decide, by decide⟩
  · exact ⟨s4_c123, s4_c012, by decide, by decide, by decide⟩
  · exact ⟨s4_c132, s4_c013, by decide, by decide, by decide⟩
  · exact ⟨s4_c012, 1, by decide, by decide, by decide⟩
  · exact ⟨s4_c021, 1, by decide, by decide, by decide⟩
  · exact ⟨s4_c013, 1, by decide, by decide, by decide⟩
  · exact ⟨s4_c031, 1, by decide, by decide, by decide⟩
  · exact ⟨s4_c023, 1, by decide, by decide, by decide⟩
  · exact ⟨s4_c032, 1, by decide, by decide, by decide⟩
  · exact ⟨s4_c123, 1, by decide, by decide, by decide⟩
  · exact ⟨s4_c132, 1, by decide, by decide, by decide⟩

private theorem s4_even_prod_two_squares :
    ∀ σ : Equiv.Perm (Fin 4), Equiv.Perm.sign σ = 1 →
      ∃ x y : Equiv.Perm (Fin 4), σ = x ^ 2 * y ^ 2 := by
  intro σ hσ
  obtain ⟨a, b, ha3, hb3, rfl⟩ := s4_even_prod_two_order3 σ hσ
  refine ⟨a ^ 2, b ^ 2, ?_⟩
  have hsq : ∀ z : Equiv.Perm (Fin 4), z ^ 3 = 1 → (z ^ 2) ^ 2 = z := fun z hz => by
    rw [← pow_mul, show 2 * 2 = 3 + 1 by rfl, pow_succ, hz, one_mul]
  rw [hsq a ha3, hsq b hb3]

private theorem s4_a4_sq_card :
    (a4Elems.image (· ^ 2)).card = 9 := by decide

private theorem a4Elems_v4_eq :
    a4Elems.filter (fun x => x ^ 2 = 1) = {1, s4_v1, s4_v2, s4_v3} := by decide

private theorem s4_v4_mul :
    ∀ x y : Equiv.Perm (Fin 4),
      Equiv.Perm.sign x = 1 → x ^ 2 = 1 → Equiv.Perm.sign y = 1 → y ^ 2 = 1 → (x * y) ^ 2 = 1 := by
  intro x y hx hx2 hy hy2
  have hx' : x ∈ ({1, s4_v1, s4_v2, s4_v3} : Finset (Equiv.Perm (Fin 4))) := by
    rw [← a4Elems_v4_eq]; exact Finset.mem_filter.mpr ⟨mem_a4Elems_of_sign_one hx, hx2⟩
  have hy' : y ∈ ({1, s4_v1, s4_v2, s4_v3} : Finset (Equiv.Perm (Fin 4))) := by
    rw [← a4Elems_v4_eq]; exact Finset.mem_filter.mpr ⟨mem_a4Elems_of_sign_one hy, hy2⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx' hy'
  rcases hx' with rfl | rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl | rfl <;> decide

private theorem s4_v4_conj :
    ∀ x g : Equiv.Perm (Fin 4),
      Equiv.Perm.sign x = 1 → x ^ 2 = 1 → (g * x * g⁻¹) ^ 2 = 1 := by
  intro x g _ hx
  rw [conj_pow, hx, mul_one, mul_inv_cancel]

private theorem a4Elems_v4_card :
    (a4Elems.filter (fun x => x ^ 2 = 1)).card = 4 := by decide

private theorem a4Elems_no_order4 :
    ∀ x ∈ a4Elems, x ^ 4 = 1 → x ^ 2 = 1 := by decide

private theorem s4_no_order4 :
    ∀ x : Equiv.Perm (Fin 4), Equiv.Perm.sign x = 1 → x ^ 4 = 1 → x ^ 2 = 1 :=
  fun x hx hx4 => a4Elems_no_order4 x (mem_a4Elems_of_sign_one hx) hx4

private def a4_V4 : Subgroup (alternatingGroup (Fin 4)) where
  carrier := {x | x ^ 2 = 1}
  mul_mem' := fun {x y} hx hy => Subtype.ext (s4_v4_mul x.1 y.1 x.2 (congrArg Subtype.val hx) y.2 (congrArg Subtype.val hy))
  one_mem' := by simp
  inv_mem' := fun {x} hx => by show x⁻¹ ^ 2 = 1; rw [inv_pow, hx, inv_one]

private instance : a4_V4.Normal :=
  ⟨fun x hx g => Subtype.ext (s4_v4_conj x.1 g.1 x.2 (congrArg Subtype.val hx))⟩

private theorem a4_V4_card_eq : Nat.card a4_V4 = 4 := by
  classical
  haveI : Fintype a4_V4 := Fintype.ofFinite a4_V4
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hbij : (Finset.univ.filter (fun x : alternatingGroup (Fin 4) => x ∈ a4_V4)).card =
      (a4Elems.filter (fun x => x ^ 2 = 1)).card := by
    refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
    · intro x hx
      have hx2 : x ^ 2 = 1 := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨mem_a4Elems_of_sign_one x.2, congrArg Subtype.val hx2⟩
    · intro x₁ _ x₂ _ heq; exact Subtype.ext heq
    · intro σ hσ
      rcases Finset.mem_filter.mp hσ with ⟨hσ_mem, hσ2⟩
      exact ⟨⟨σ, a4Elems_sub_A4 σ hσ_mem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext hσ2⟩, rfl⟩
  rw [hbij, a4Elems_v4_card]

/-- `A₄` has no subgroup of order `6` (squares of elements cover 9 elements). -/
private theorem a4_no_subgroup_card_six (U : Subgroup (alternatingGroup (Fin 4))) :
    Nat.card U ≠ 6 := by
  classical
  intro h6
  have hind : U.index = 2 := by
    have := Subgroup.card_mul_index U
    rw [h6, a4_card] at this; omega
  haveI : U.Normal := Subgroup.normal_of_index_eq_two hind
  have hsq : ∀ x : alternatingGroup (Fin 4), x ^ 2 ∈ U := by
    intro x
    have hq : (QuotientGroup.mk' U x) ^ 2 = 1 := by
      have := pow_natCard_eq_one (QuotientGroup.mk' U x)
      rwa [← Subgroup.index_eq_card, hind] at this
    rw [← map_pow] at hq
    exact (QuotientGroup.eq_one_iff _).mp hq
  have hsq9 : ((Finset.univ : Finset (alternatingGroup (Fin 4))).image (fun x => x ^ 2)).card = 9 := by
    rw [← s4_a4_sq_card]
    refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨τ, _, rfl⟩
      exact Finset.mem_image.mpr ⟨τ.1, mem_a4Elems_of_sign_one τ.2, rfl⟩
    · intro x₁ _ x₂ _ heq; exact Subtype.ext heq
    · intro σ hσ
      rcases Finset.mem_image.mp hσ with ⟨τ, hτ, rfl⟩
      exact ⟨⟨τ, a4Elems_sub_A4 τ hτ⟩ ^ 2,
        Finset.mem_image.mpr ⟨⟨τ, a4Elems_sub_A4 τ hτ⟩, Finset.mem_univ _, rfl⟩, rfl⟩
  have hsub : (Finset.univ.image (fun x : alternatingGroup (Fin 4) => x ^ 2)) ⊆
      Finset.univ.filter (· ∈ U) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsq x⟩
  have hle := Finset.card_le_card hsub
  rw [hsq9] at hle
  have hUcard : (Finset.univ.filter (· ∈ U)).card = 6 := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]; exact h6
  omega

/-- Helper: `n`-torsion subgroup of any abelian group (avoids heavy `isDefEq` on nested subtypes). -/
private def torsionSubgroup {M : Type*} [Group M] (hcomm : ∀ x y : M, x * y = y * x) (n : ℕ) :
    Subgroup M where
  carrier := {x : M | x ^ n = 1}
  mul_mem' := fun {x y} hx hy => by
    have hx' : x ^ n = 1 := hx
    have hy' : y ^ n = 1 := hy
    have hpow : ∀ k : ℕ, (x * y) ^ k = x ^ k * y ^ k := fun k => by
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [pow_succ, pow_succ, pow_succ, ihk]
        calc x ^ k * y ^ k * (x * y) = x ^ k * (y ^ k * x) * y := by group
          _ = x ^ k * (x * y ^ k) * y := by rw [hcomm (y ^ k) x]
          _ = x ^ k * x * (y ^ k * y) := by group
    show (x * y) ^ n = 1
    rw [hpow n, hx', hy', mul_one]
  one_mem' := one_pow n
  inv_mem' := fun {x} hx => by
    have hx' : x ^ n = 1 := hx
    show x⁻¹ ^ n = 1
    rw [inv_pow, hx', inv_one]

/-- In any finite abelian group of order `3 * 2^s`, the `3`-torsion subgroup has order `3`. -/
private theorem torsionSubgroup_card_three {M : Type*} [Group M] [Finite M]
    (hcomm : ∀ x y : M, x * y = y * x) {s : ℕ} (hM : Nat.card M = 3 * 2 ^ s) :
    Nat.card (torsionSubgroup hcomm 3) = 3 := by
  haveI : Fintype M := Fintype.ofFinite M
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨x₀, hx₀⟩ := exists_prime_orderOf_dvd_card (G := M) 3
    (by rw [← Nat.card_eq_fintype_card, hM]; exact dvd_mul_right 3 _)
  let S3M := torsionSubgroup hcomm 3
  have hzp_le : Subgroup.zpowers x₀ ≤ S3M := by
    rintro _ ⟨k, rfl⟩
    show (x₀ ^ k) ^ 3 = 1
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hx₀, pow_orderOf_eq_one, one_zpow]
  have hS3M_dvd : Nat.card S3M ∣ 3 * 2 ^ s := hM ▸ Subgroup.card_subgroup_dvd_card S3M
  have hnot2 : ¬ 2 ∣ Nat.card S3M := by
    intro h2
    haveI : Fintype S3M := Fintype.ofFinite S3M
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card (G := S3M) 2
      (by rw [← Nat.card_eq_fintype_card]; exact h2)
    have h1 : y ^ 3 = 1 := Subtype.ext y.2
    have h2' : y ^ 2 = 1 := hy ▸ pow_orderOf_eq_one y
    have hy1 : y = 1 := by
      have hmul : y * y ^ 2 = y ^ 3 := (pow_succ' y 2).symm
      rw [h2', mul_one, h1] at hmul; exact hmul
    rw [hy1, orderOf_one] at hy; omega
  have hS3M_dvd3 : Nat.card S3M ∣ 3 :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr hnot2).pow_left s).symm.dvd_of_dvd_mul_right hS3M_dvd
  have h3_dvd : 3 ∣ Nat.card S3M := by
    have := card_dvd_of_le hzp_le; rwa [Nat.card_zpowers, hx₀] at this
  exact Nat.dvd_antisymm hS3M_dvd3 h3_dvd

/-- **Subcase 3b Core:** Any finite group `B` with a normal subgroup `K ◁ B` isomorphic to `A₄`
such that `B ⧸ K` is a `2`-group satisfies the Herzog–Schönheim Conjecture! -/
theorem satisfiesHS_of_normal_A4_two_quotient.{u, v}
    {B : Type u} [Group B] [Finite B] (K : Subgroup B) [K.Normal]
    (eK : K ≃* alternatingGroup (Fin 4))
    {r : ℕ} (hQ : Nat.card (B ⧸ K) = 2 ^ r) :
    SatisfiesHS.{u, v} B := by
  classical
  haveI : Fintype B := Fintype.ofFinite B
  haveI : Fintype K := Fintype.ofFinite K
  haveI : Fintype (B ⧸ K) := Fintype.ofFinite (B ⧸ K)
  have hK_card : Nat.card K = 12 := (Nat.card_congr eK.toEquiv).trans a4_card
  let V : Subgroup K := a4_V4.comap eK.toMonoidHom
  have hV_card : Nat.card V = 4 := by
    have heq : Nat.card V = Nat.card a4_V4 := Nat.card_congr
      { toFun := fun x => ⟨eK x.1, x.2⟩
        invFun := fun y => ⟨eK.symm y.1, by simp [V, y.2]⟩
        left_inv := fun _ => by ext; simp
        right_inv := fun _ => by ext; simp }
    rw [heq, a4_V4_card_eq]
  have hU_cases : ∀ U : Subgroup K,
      Nat.card U = 1 ∨ Nat.card U = 2 ∨ Nat.card U = 3 ∨ Nat.card U = 4 ∨ Nat.card U = 12 := by
    intro U
    have hdvd : Nat.card U ∣ 12 := hK_card ▸ Subgroup.card_subgroup_dvd_card U
    have hne6 : Nat.card U ≠ 6 := by
      intro h6
      let U' : Subgroup (alternatingGroup (Fin 4)) := U.map eK.toMonoidHom
      have hcardU' : Nat.card U' = 6 := by
        have heq : Nat.card U' = Nat.card U := Nat.card_congr
          (Equiv.ofBijective (fun x : U => (⟨eK x.1, ⟨x.1, x.2, rfl⟩⟩ : U'))
            ⟨fun a b h => Subtype.ext (eK.injective (by simpa using h)),
             fun ⟨_, y, hy, rfl⟩ => ⟨⟨y, hy⟩, rfl⟩⟩).symm
        rw [heq, h6]
      exact a4_no_subgroup_card_six U' hcardU'
    have hle : Nat.card U ≤ 12 := Nat.le_of_dvd (by decide) hdvd
    have hpos : 0 < Nat.card U := Nat.card_pos
    interval_cases h : Nat.card U <;> simp_all
  have hU_le_V : ∀ U : Subgroup K, ¬ 3 ∣ Nat.card U → U ≤ V := by
    intro U hndvd x hx
    have hord_dvd : orderOf x ∣ 4 := by
      have hdvd : orderOf x ∣ Nat.card U := orderOf_dvd_card_of_mem hx
      rcases hU_cases U with h1 | h2 | h3 | h4 | h12
      · rw [h1] at hdvd; exact dvd_trans hdvd (by decide)
      · rw [h2] at hdvd; exact dvd_trans hdvd (by decide)
      · exact absurd (by omega) hndvd
      · rwa [h4] at hdvd
      · exact absurd (by omega) hndvd
    have hpow4 : (eK x) ^ 4 = 1 := by
      rw [← map_pow, orderOf_dvd_iff_pow_eq_one.mp hord_dvd, map_one]
    exact Subtype.ext (s4_no_order4 (eK x).1 (eK x).2 (congrArg Subtype.val hpow4))
  have hcoset_hit_V : ∀ (U : Subgroup K), Nat.card U = 3 → ∀ (y₀ g : K),
      ∃ v ∈ V, ∃ u ∈ U, y₀ * v = g * u := by
    intro U hU3 y₀ g
    let f : V × U → K := fun p => p.1.1 * p.2.1
    have hfinj : Function.Injective f := by
      rintro ⟨⟨v₁, hv₁⟩, ⟨u₁, hu₁⟩⟩ ⟨⟨v₂, hv₂⟩, ⟨u₂, hu₂⟩⟩ heq
      change v₁ * u₁ = v₂ * u₂ at heq
      have hmem : v₂⁻¹ * v₁ = u₂ * u₁⁻¹ := by
        calc v₂⁻¹ * v₁ = v₂⁻¹ * (v₁ * u₁) * u₁⁻¹ := by group
          _ = v₂⁻¹ * (v₂ * u₂) * u₁⁻¹ := by rw [heq]
          _ = u₂ * u₁⁻¹ := by group
      have hinV : u₂ * u₁⁻¹ ∈ V := hmem ▸ V.mul_mem (V.inv_mem hv₂) hv₁
      have hinU : u₂ * u₁⁻¹ ∈ U := U.mul_mem hu₂ (U.inv_mem hu₁)
      have ho1 : orderOf (u₂ * u₁⁻¹) ∣ 4 := hV_card ▸ orderOf_dvd_card_of_mem hinV
      have ho2 : orderOf (u₂ * u₁⁻¹) ∣ 3 := hU3 ▸ orderOf_dvd_card_of_mem hinU
      have h1 : u₂ * u₁⁻¹ = 1 :=
        orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one ((by decide : Nat.Coprime 4 3).gcd_eq_one ▸ Nat.dvd_gcd ho1 ho2))
      have hu_eq : u₁ = u₂ := by
        calc u₁ = 1 * u₁ := (one_mul _).symm
          _ = (u₂ * u₁⁻¹) * u₁ := by rw [h1]
          _ = u₂ := by group
      have hv_eq : v₁ = v₂ := mul_right_cancel (hu_eq ▸ heq)
      exact Prod.ext (Subtype.ext hv_eq) (Subtype.ext hu_eq)
    have hfsurj : Function.Surjective f :=
      Finite.injective_iff_surjective_of_equiv
        (Fintype.equivOfCardEq (by
          rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
              ← Nat.card_eq_fintype_card, hV_card, hU3, hK_card])) |>.mp hfinj
    obtain ⟨⟨⟨v, hv⟩, ⟨u, hu⟩⟩, hvu⟩ := hfsurj (y₀⁻¹ * g)
    refine ⟨v, hv, u⁻¹, U.inv_mem hu, ?_⟩
    change v * u = y₀⁻¹ * g at hvu
    calc y₀ * v = y₀ * (v * u) * u⁻¹ := by group
      _ = y₀ * (y₀⁻¹ * g) * u⁻¹ := by rw [hvu]
      _ = g * u⁻¹ := by group
  -- Now prove SatisfiesHS B!
  intro ι _ P hcard
  by_contra hdistinct
  push_neg at hdistinct
  let π : B →* B ⧸ K := QuotientGroup.mk' K
  let U (i : ι) : Subgroup K := (P.parts i).subgroupOf K
  let L (i : ι) : Subgroup (B ⧸ K) := (P.parts i).map π
  let J : Finset ι := Finset.univ.filter (fun i => ¬ 3 ∣ Nat.card (U i))
  have hJ_ne : J.Nonempty := by
    by_contra hJ_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hJ_empty
    have hall3 : ∀ i : ι, 3 ∣ Nat.card (U i) := by
      intro i; by_contra hnd
      have : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnd⟩
      rw [hJ_empty] at this; exact Finset.notMem_empty i this
    have hall_pow2 : ∀ i : ι, ∃ k ≥ 1, (P.parts i).index = 2 ^ k := by
      intro i
      have hUi_idx : (U i).index ∣ 2 ^ 2 := by
        have h1 := Subgroup.index_mul_card (U i)
        rw [hK_card] at h1
        rcases hall3 i with ⟨q, hq⟩
        rw [hq] at h1
        have hmul : 3 * ((U i).index * q) = 3 * 4 := by linarith
        exact ⟨q, (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hmul).symm⟩
      rcases (Nat.dvd_prime_pow Nat.prime_two).mp hUi_idx with ⟨a, _, ha⟩
      have hLi_idx : (L i).index ∣ 2 ^ r := by
        rw [← hQ]; exact ⟨Nat.card (L i), (Subgroup.index_mul_card (L i)).symm⟩
      rcases (Nat.dvd_prime_pow Nat.prime_two).mp hLi_idx with ⟨b, _, hb⟩
      have hidx : (P.parts i).index = 2 ^ (b + a) := by
        rw [index_mul_eq_quotient_mul_inter K (P.parts i), ha, hb, pow_add]
      have hne1 : (P.parts i).index ≠ 1 := by
        intro h1
        have htop : P.parts i = ⊤ := Subgroup.index_eq_one.mp h1
        obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card hcard i
        have h1_mem : P.reps j ∈ P.reps i • (P.parts i : Set B) :=
          ⟨(P.reps i)⁻¹ * P.reps j, htop.symm ▸ Subgroup.mem_top _, by
            change P.reps i * ((P.reps i)⁻¹ * P.reps j) = P.reps j; group⟩
        have h2_mem : P.reps j ∈ P.reps j • (P.parts j : Set B) :=
          ⟨1, (P.parts j).one_mem, mul_one _⟩
        exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ i) (Set.mem_univ j) hj.symm) h1_mem h2_mem
      have hpos : 1 ≤ b + a := by
        by_contra h0; have hz : b + a = 0 := by omega
        rw [hz, pow_zero] at hidx; exact hne1 hidx
      exact ⟨b + a, hpos, hidx⟩
    let kOf (i : ι) : ℕ := Classical.choose (hall_pow2 i)
    have hk_spec : ∀ i : ι, 1 ≤ kOf i ∧ (P.parts i).index = 2 ^ (kOf i) :=
      fun i => Classical.choose_spec (hall_pow2 i)
    have hι_ne : (Finset.univ : Finset ι).Nonempty :=
      Fintype.card_pos_iff.mp (by omega) |> fun ⟨i⟩ => ⟨i, Finset.mem_univ i⟩
    obtain ⟨imax, _, himax⟩ := Finset.exists_max_image Finset.univ kOf hι_ne
    let kmax := kOf imax
    have hkinj : Set.InjOn (fun i => kmax - kOf i) ((Finset.univ : Finset ι) : Set ι) := by
      intro i₁ _ i₂ _ heq
      dsimp only at heq
      by_contra hne
      have h1 : kOf i₁ ≤ kmax := himax i₁ (Finset.mem_univ i₁)
      have h2 : kOf i₂ ≤ kmax := himax i₂ (Finset.mem_univ i₂)
      have hkeq : kOf i₁ = kOf i₂ := by omega
      exact hdistinct i₁ i₂ hne (by rw [(hk_spec i₁).2, (hk_spec i₂).2, hkeq])
    have hsum_one : (∑ i : ι, (1 : ℚ) / ((P.parts i).index : ℚ)) = 1 := by
      have hcov : (Finset.univ : Finset B) =
          Finset.univ.biUnion (fun i => (Finset.univ.filter (· ∈ P.parts i)).image (P.reps i * ·)) := by
        ext g; simp only [Finset.mem_univ, true_iff, Finset.mem_biUnion, Finset.mem_image,
          Finset.mem_filter, true_and]
        have hg : g ∈ ⋃ i, P.reps i • (P.parts i : Set B) := by rw [P.covers]; trivial
        rcases Set.mem_iUnion.mp hg with ⟨i, h, hh, hgh⟩; exact ⟨i, h, hh, hgh⟩
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset ι)
          (fun i => (Finset.univ.filter (· ∈ P.parts i)).image (P.reps i * ·)) := by
        intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]
        intro g hgi hgj
        rcases Finset.mem_image.mp hgi with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp hgj with ⟨b, hb, hba⟩
        exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ i) (Set.mem_univ j) hij)
          ⟨a, (Finset.mem_filter.mp ha).2, rfl⟩ ⟨b, (Finset.mem_filter.mp hb).2, hba⟩
      have hcardB : Nat.card B = ∑ i : ι, Nat.card (P.parts i) := by
        rw [Nat.card_eq_fintype_card, ← Finset.card_univ, hcov, Finset.card_biUnion hdisj]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.card_image_of_injective _ (mul_right_injective _),
            Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hBpos : (0 : ℚ) < (Nat.card B : ℚ) := by exact_mod_cast (Nat.card_pos (α := B))
      have hmulB : (∑ i : ι, (1 : ℚ) / ((P.parts i).index : ℚ)) * (Nat.card B : ℚ) = (Nat.card B : ℚ) := by
        rw [Finset.sum_mul]
        have hterm : ∀ i : ι, (1 : ℚ) / ((P.parts i).index : ℚ) * (Nat.card B : ℚ) =
            (Nat.card (P.parts i) : ℚ) := by
          intro i
          have h1 := Subgroup.index_mul_card (P.parts i)
          have hne0 : ((P.parts i).index : ℚ) ≠ 0 :=
            by exact_mod_cast (Subgroup.index_ne_zero_of_finite (H := P.parts i))
          rw [← h1]; push_cast; field_simp [hne0]
        rw [Finset.sum_congr rfl (fun i _ => hterm i)]
        exact_mod_cast hcardB.symm
      exact mul_right_cancel₀ (ne_of_gt hBpos) (by linarith)
    have hmul_lt : (∑ i : ι, ((2 ^ (kmax - kOf i) : ℕ) : ℚ)) < ((2 ^ kmax : ℕ) : ℚ) := by
      rw [← Finset.sum_image (f := fun m => ((2 ^ m : ℕ) : ℚ)) hkinj]
      have hlt := sum_prime_pow_lt (q := 2) (k := kmax - 1) (by decide)
        (s := Finset.univ.image (fun i => kmax - kOf i)) (by
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨i, _, rfl⟩
          have h1 := (hk_spec i).1; have h2 := himax i (Finset.mem_univ i); omega)
      have h2k : ((2 : ℚ) / ((2 : ℚ) - 1)) * ((2 ^ (kmax - 1) : ℕ) : ℚ) = ((2 ^ kmax : ℕ) : ℚ) := by
        have hkmax_pos : 1 ≤ kmax := (hk_spec imax).1
        have heq : 2 * 2 ^ (kmax - 1) = 2 ^ kmax := by
          rw [← pow_succ', Nat.sub_add_cancel hkmax_pos]
        norm_num; exact_mod_cast heq
      linarith
    have hmul_eq : (∑ i : ι, ((2 ^ (kmax - kOf i) : ℕ) : ℚ)) = ((2 ^ kmax : ℕ) : ℚ) := by
      have h1 : (∑ i : ι, (1 : ℚ) / ((P.parts i).index : ℚ)) * ((2 ^ kmax : ℕ) : ℚ) =
          1 * ((2 ^ kmax : ℕ) : ℚ) := congrArg (· * ((2 ^ kmax : ℕ) : ℚ)) hsum_one
      rw [Finset.sum_mul, one_mul] at h1
      rw [← h1]
      apply Finset.sum_congr rfl
      intro i _
      have hle : kOf i ≤ kmax := himax i (Finset.mem_univ i)
      have hpow : 2 ^ (kmax - kOf i) * 2 ^ (kOf i) = 2 ^ kmax := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [(hk_spec i).2]
      have hne0 : ((2 ^ (kOf i) : ℕ) : ℚ) ≠ 0 := by positivity
      have hpow_q : ((2 ^ (kmax - kOf i) : ℕ) : ℚ) * ((2 ^ (kOf i) : ℕ) : ℚ) = ((2 ^ kmax : ℕ) : ℚ) :=
        by exact_mod_cast hpow
      field_simp [hne0]; linarith
    linarith
  -- Every j ∈ J has |P.parts j| a power of 2, pairwise distinct!
  have hJ_pow2 : ∀ j ∈ J, ∃ w : ℕ, Nat.card (P.parts j) = 2 ^ w := by
    intro j hj
    have hU_ndvd : ¬ 3 ∣ Nat.card (U j) := (Finset.mem_filter.mp hj).2
    have hU_p2 : ∃ a : ℕ, Nat.card (U j) = 2 ^ a := by
      rcases hU_cases (U j) with h1 | h2 | h3 | h4 | h12
      · exact ⟨0, h1⟩
      · exact ⟨1, h2⟩
      · exact absurd (by omega) hU_ndvd
      · exact ⟨2, h4⟩
      · exact absurd (by omega) hU_ndvd
    have hL_p2 : ∃ b : ℕ, Nat.card (L j) = 2 ^ b :=
      (Nat.dvd_prime_pow Nat.prime_two).mp (hQ ▸ Subgroup.card_subgroup_dvd_card (L j)) |>
        fun ⟨b, _, hb⟩ => ⟨b, hb⟩
    rcases hU_p2 with ⟨a, ha⟩
    rcases hL_p2 with ⟨b, hb⟩
    exact ⟨b + a, by rw [card_eq_card_map_mul_card_subgroupOf K (P.parts j), ha, hb, pow_add]⟩
  let wOf (j : ι) : ℕ := if h : j ∈ J then Classical.choose (hJ_pow2 j h) else 0
  have hw_spec : ∀ j ∈ J, Nat.card (P.parts j) = 2 ^ (wOf j) := fun j hj => by
    simp only [wOf, dif_pos hj]; exact Classical.choose_spec (hJ_pow2 j hj)
  obtain ⟨jstar, hjstar_J, hjstar_max⟩ := Finset.exists_max_image J wOf hJ_ne
  have hwinj : Set.InjOn wOf (J : Set ι) := by
    intro j₁ hj₁ j₂ hj₂ heq
    by_contra hne
    have hcard_eq : Nat.card (P.parts j₁) = Nat.card (P.parts j₂) := by
      rw [hw_spec j₁ hj₁, hw_spec j₂ hj₂, heq]
    have hm1 := Subgroup.index_mul_card (P.parts j₁)
    have hm2 := Subgroup.index_mul_card (P.parts j₂)
    exact hdistinct j₁ j₂ hne
      (Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := P.parts j₁)) (by rw [hm1, ← hm2, hcard_eq]))
  have hWtot_lt : (∑ j ∈ J, (Nat.card (P.parts j) : ℚ)) < 2 * (Nat.card (P.parts jstar) : ℚ) := by
    have hcast : (∑ j ∈ J, (Nat.card (P.parts j) : ℚ)) = ∑ j ∈ J, ((2 ^ (wOf j) : ℕ) : ℚ) :=
      Finset.sum_congr rfl (fun j hj => by rw [hw_spec j hj])
    rw [hcast, hw_spec jstar hjstar_J, ← Finset.sum_image (f := fun k => ((2 ^ k : ℕ) : ℚ)) hwinj]
    exact sum_two_pow_lt (fun k hk => by rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩; exact hjstar_max j hj)
  -- Unified fiber count on every x ∈ π(g_jstar) • L(jstar): S(x) ≥ 3 * |U(jstar)|!
  let Cstar : Finset (B ⧸ K) := (Finset.univ.filter (· ∈ L jstar)).image (π (P.reps jstar) * ·)
  have hCstar_card : Cstar.card = Nat.card (L jstar) := by
    rw [Finset.card_image_of_injective _ (mul_right_injective _),
        Nat.card_eq_fintype_card, Fintype.card_subtype]
  let UnionJ : Finset B := J.biUnion (fun j => (Finset.univ.filter (· ∈ P.parts j)).image (P.reps j * ·))
  have hUnionJ_card : UnionJ.card = ∑ j ∈ J, Nat.card (P.parts j) := by
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl; intro j _
      rw [Finset.card_image_of_injective _ (mul_right_injective _),
          Nat.card_eq_fintype_card, Fintype.card_subtype]
    · intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]
      intro g hgi hgj
      rcases Finset.mem_image.mp hgi with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hgj with ⟨b, hb, hba⟩
      exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ i) (Set.mem_univ j) hij)
        ⟨a, (Finset.mem_filter.mp ha).2, rfl⟩ ⟨b, (Finset.mem_filter.mp hb).2, hba⟩
  have hfiber_ge : ∀ x ∈ Cstar, 3 * Nat.card (U jstar) ≤ (UnionJ.filter (fun g => π g = x)).card := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, hyx⟩
    rcases (Finset.mem_filter.mp hy).2 with ⟨h₀, hh₀, rfl⟩
    let rx : B := P.reps jstar * h₀
    have hrx : π rx = x := by rw [map_mul]; exact hyx
    let F : Finset B := Finset.univ.filter (fun g => π g = x)
    have hF_card : F.card = 12 := by
      have hset : F = (Finset.univ.filter (· ∈ K)).image (rx * ·) := by
        ext g; simp only [F, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · intro hπ; refine ⟨rx⁻¹ * g, ?_, by group⟩
          rw [← QuotientGroup.eq_one_iff]; change π (rx⁻¹ * g) = 1
          rw [map_mul, map_inv, hrx, hπ, inv_mul_cancel]
        · rintro ⟨k, hk, rfl⟩
          have h1 : π k = 1 := (QuotientGroup.eq_one_iff k).mpr hk
          rw [map_mul, hrx, h1, mul_one]
      rw [hset, Finset.card_image_of_injective _ (mul_right_injective rx),
          ← hK_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
    let I_notJ : Finset ι := Finset.univ.filter (fun i => i ∉ J ∧
      ∃ g ∈ F, g ∈ P.reps i • (P.parts i : Set B))
    have hF_split : F.card = (UnionJ.filter (fun g => π g = x)).card +
        ∑ i ∈ I_notJ, (((Finset.univ.filter (· ∈ P.parts i)).image (P.reps i * ·)).filter (fun g => π g = x)).card := by
      have hpartF : F = (UnionJ.filter (fun g => π g = x)) ∪
          I_notJ.biUnion (fun i => ((Finset.univ.filter (· ∈ P.parts i)).image (P.reps i * ·)).filter (fun g => π g = x)) := by
        ext g
        simp only [F, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
          Finset.mem_univ, true_and, UnionJ, I_notJ]
        constructor
        · intro hπ
          have hcov : g ∈ ⋃ i, P.reps i • (P.parts i : Set B) := by rw [P.covers]; trivial
          rcases Set.mem_iUnion.mp hcov with ⟨i, h, hh, hgh⟩
          change P.reps i * h = g at hgh
          by_cases hiJ : i ∈ J
          · left; exact ⟨⟨i, hiJ, h, hh, hgh⟩, hπ⟩
          · right; exact ⟨i, ⟨hiJ, g, hπ, ⟨h, hh, hgh⟩⟩, ⟨h, hh, hgh⟩, hπ⟩
        · rintro (⟨_, hπ⟩ | ⟨_, _, _, hπ⟩) <;> exact hπ
      have hdisj_LR : Disjoint (UnionJ.filter (fun g => π g = x))
          (I_notJ.biUnion (fun i => ((Finset.univ.filter (· ∈ P.parts i)).image (P.reps i * ·)).filter (fun g => π g = x))) := by
        rw [Finset.disjoint_left]
        intro g hgL hgR
        rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hgL).1 with ⟨j, hjJ, hgj⟩
        rcases Finset.mem_image.mp hgj with ⟨a, ha, rfl⟩
        rcases Finset.mem_biUnion.mp hgR with ⟨i, hi_notJ, hgi⟩
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hgi).1 with ⟨b, hb, hba⟩
        have hij : j ≠ i := fun h => (Finset.mem_filter.mp hi_notJ).2.1 (h ▸ hjJ)
        exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ j) (Set.mem_univ i) hij)
          ⟨a, (Finset.mem_filter.mp ha).2, rfl⟩ ⟨b, (Finset.mem_filter.mp hb).2, hba⟩
      have hdisj_R : Set.PairwiseDisjoint (I_notJ : Set ι)
          (fun i => ((Finset.univ.filter (· ∈ P.parts i)).image (P.reps i * ·)).filter (fun g => π g = x)) := by
        intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]
        intro g hgi hgj
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hgi).1 with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hgj).1 with ⟨b, hb, hba⟩
        exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ i) (Set.mem_univ j) hij)
          ⟨a, (Finset.mem_filter.mp ha).2, rfl⟩ ⟨b, (Finset.mem_filter.mp hb).2, hba⟩
      rw [hpartF, Finset.card_union_of_disjoint hdisj_LR, Finset.card_biUnion hdisj_R]
    -- Every i ∈ I_notJ has |U i| = 3 (cannot be 12 since rx ∈ g_jstar H_jstar meets F!)
    have hUi_eq3 : ∀ i ∈ I_notJ, Nat.card (U i) = 3 := by
      intro i hi
      have h3dvd : 3 ∣ Nat.card (U i) := by
        have hnotJ := (Finset.mem_filter.mp hi).2.1
        simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnotJ
        exact hnotJ
      rcases hU_cases (U i) with h1 | h2 | h3 | h4 | h12
      · omega
      · omega
      · exact h3
      · omega
      · exfalso
        rcases (Finset.mem_filter.mp hi).2.2 with ⟨g₀, hg₀F, a, ha, hga⟩
        have htop : U i = ⊤ := Subgroup.eq_top_of_card_eq (U i) (h12.trans hK_card.symm)
        have hK_le : K ≤ P.parts i := fun k hk => by
          have : (⟨k, hk⟩ : K) ∈ U i := by rw [htop]; trivial
          exact this
        have hdiffK : g₀⁻¹ * rx ∈ K := by
          rw [← QuotientGroup.eq_one_iff]; change π (g₀⁻¹ * rx) = 1
          rw [map_mul, map_inv, (Finset.mem_filter.mp hg₀F).2, hrx, inv_mul_cancel]
        have h1 : rx ∈ P.reps i • (P.parts i : Set B) :=
          ⟨a * (g₀⁻¹ * rx), (P.parts i).mul_mem ha (hK_le hdiffK), by
            change P.reps i * (a * (g₀⁻¹ * rx)) = rx; change P.reps i * a = g₀ at hga
            rw [← mul_assoc, hga]; group⟩
        have h2 : rx ∈ P.reps jstar • (P.parts jstar : Set B) := ⟨h₀, hh₀, rfl⟩
        have hij : i ≠ jstar := fun h => (Finset.mem_filter.mp hi).2.1 (h ▸ hjstar_J)
        exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ i) (Set.mem_univ jstar) hij) h1 h2
    have hfiber_i_card : ∀ i ∈ I_notJ,
        (((Finset.univ.filter (· ∈ P.parts i)).image (P.reps i * ·)).filter (fun g => π g = x)).card = 3 := by
      intro i hi
      rcases (Finset.mem_filter.mp hi).2.2 with ⟨g₀, hg₀F, a₀, ha₀, hga₀⟩
      change P.reps i * a₀ = g₀ at hga₀
      have hset : ((Finset.univ.filter (· ∈ P.parts i)).image (P.reps i * ·)).filter (fun g => π g = x) =
          (Finset.univ.filter (· ∈ U i)).image (fun k : K => g₀ * (k : B)) := by
        ext g; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨h, hh, rfl⟩, hπ⟩
          have hmemK : a₀⁻¹ * h ∈ K := by
            rw [← QuotientGroup.eq_one_iff]; change π (a₀⁻¹ * h) = 1
            have h1 : π (P.reps i) * π a₀ = x := by rw [← map_mul, hga₀]; exact (Finset.mem_filter.mp hg₀F).2
            have h2 : π (P.reps i) * π h = x := by rw [← map_mul]; exact hπ
            rw [map_mul, map_inv, mul_left_cancel (h1.trans h2.symm), inv_mul_cancel]
          refine ⟨⟨a₀⁻¹ * h, hmemK⟩, (P.parts i).mul_mem ((P.parts i).inv_mem ha₀) hh, ?_⟩
          change g₀ * (a₀⁻¹ * h) = P.reps i * h; rw [← hga₀]; group
        · rintro ⟨k, hk, rfl⟩
          refine ⟨⟨a₀ * (k : B), (P.parts i).mul_mem ha₀ hk, by rw [← hga₀]; group⟩, ?_⟩
          have h1 : π (k : B) = 1 := (QuotientGroup.eq_one_iff _).mpr k.2
          rw [map_mul, (Finset.mem_filter.mp hg₀F).2, h1, mul_one]
      rw [hset, Finset.card_image_of_injective _ (fun k₁ k₂ h => Subtype.ext (mul_left_cancel h)),
          ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact hUi_eq3 i hi
    -- Each i ∈ I_notJ hits V \ U(jstar) in a unique element, so |I_notJ| ≤ 4 - |U(jstar)|!
    have hI_le : I_notJ.card ≤ 4 - Nat.card (U jstar) := by
      have hUstar_le_V : U jstar ≤ V := hU_le_V (U jstar) (Finset.mem_filter.mp hjstar_J).2
      have hhitV : ∀ i ∈ I_notJ, ∃ v ∈ V, v ∉ U jstar ∧ rx * (v : B) ∈ P.reps i • (P.parts i : Set B) := by
        intro i hi
        rcases (Finset.mem_filter.mp hi).2.2 with ⟨g₀, hg₀F, a₀, ha₀, hga₀⟩
        change P.reps i * a₀ = g₀ at hga₀
        have hg₀_memK : rx⁻¹ * g₀ ∈ K := by
          rw [← QuotientGroup.eq_one_iff]; change π (rx⁻¹ * g₀) = 1
          rw [map_mul, map_inv, hrx, (Finset.mem_filter.mp hg₀F).2, inv_mul_cancel]
        obtain ⟨v, hv, u, hu, hvu⟩ := hcoset_hit_V (U i) (hUi_eq3 i hi) 1 ⟨rx⁻¹ * g₀, hg₀_memK⟩
        rw [one_mul] at hvu
        have hv_eq : rx * (v : B) = g₀ * (u : B) := by
          have hval : (v : B) = (rx⁻¹ * g₀) * (u : B) := congrArg Subtype.val hvu
          rw [hval]; group
        have hmem_i : rx * (v : B) ∈ P.reps i • (P.parts i : Set B) :=
          ⟨a₀ * (u : B), (P.parts i).mul_mem ha₀ hu, by
            change P.reps i * (a₀ * (u : B)) = rx * (v : B); rw [← mul_assoc, hga₀, hv_eq]⟩
        have hv_not : v ∉ U jstar := by
          intro hvU
          have hmem_star : rx * (v : B) ∈ P.reps jstar • (P.parts jstar : Set B) :=
            ⟨h₀ * (v : B), (P.parts jstar).mul_mem hh₀ hvU, by
              change P.reps jstar * (h₀ * (v : B)) = rx * (v : B); simp [rx, mul_assoc]⟩
          have hij : i ≠ jstar := fun h => (Finset.mem_filter.mp hi).2.1 (h ▸ hjstar_J)
          exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ i) (Set.mem_univ jstar) hij) hmem_i hmem_star
        exact ⟨v, hv, hv_not, hmem_i⟩
      let pickV (i : ι) : K := if h : i ∈ I_notJ then Classical.choose (hhitV i h) else 1
      have hpick_spec : ∀ i (hi : i ∈ I_notJ),
          pickV i ∈ V ∧ pickV i ∉ U jstar ∧ rx * (pickV i : B) ∈ P.reps i • (P.parts i : Set B) :=
        fun i hi => by simp only [pickV, dif_pos hi]; exact Classical.choose_spec (hhitV i hi)
      have hpick_inj : Set.InjOn pickV (I_notJ : Set ι) := by
        intro i₁ hi₁ i₂ hi₂ heq
        by_contra hne
        have h1 := (hpick_spec i₁ hi₁).2.2
        have h2 := (hpick_spec i₂ hi₂).2.2
        rw [heq] at h1
        exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ i₁) (Set.mem_univ i₂) hne) h1 h2
      let target : Finset K := (Finset.univ.filter (· ∈ V)) \ (Finset.univ.filter (· ∈ U jstar))
      have hsub : I_notJ.image pickV ⊆ target := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpick_spec i hi).1⟩,
          fun h => (hpick_spec i hi).2.1 (Finset.mem_filter.mp h).2⟩
      have htarget_card : target.card = 4 - Nat.card (U jstar) := by
        have hUsub : Finset.univ.filter (· ∈ U jstar) ⊆ Finset.univ.filter (· ∈ V) :=
          fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ k, hUstar_le_V (Finset.mem_filter.mp hk).2⟩
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hUsub, ← Fintype.card_subtype,
            ← Nat.card_eq_fintype_card, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hV_card]
      calc I_notJ.card = (I_notJ.image pickV).card := (Finset.card_image_of_injOn hpick_inj).symm
        _ ≤ target.card := Finset.card_le_card hsub
        _ = 4 - Nat.card (U jstar) := htarget_card
    have hsum_notJ : (∑ i ∈ I_notJ,
        (((Finset.univ.filter (· ∈ P.parts i)).image (P.reps i * ·)).filter (fun g => π g = x)).card) =
        3 * I_notJ.card := by
      rw [Finset.sum_congr rfl hfiber_i_card, Finset.sum_const, smul_eq_mul, mul_comm]
    have hUstar_le4 : Nat.card (U jstar) ≤ 4 := by
      have hle := card_dvd_of_le (hU_le_V (U jstar) (Finset.mem_filter.mp hjstar_J).2)
      rw [hV_card] at hle; exact Nat.le_of_dvd (by decide) hle
    rw [hF_card, hsum_notJ] at hF_split
    omega
  -- Sum over x ∈ Cstar: 3 * |P.parts jstar| ≤ |UnionJ| = ∑_{j ∈ J} |P.parts j| < 2 * |P.parts jstar|!
  have hWtot_ge : 3 * Nat.card (P.parts jstar) ≤ ∑ j ∈ J, Nat.card (P.parts j) := by
    have hfib_sum : (∑ x ∈ Cstar, (UnionJ.filter (fun g => π g = x)).card) ≤ UnionJ.card := by
      rw [← Finset.card_biUnion]
      · exact Finset.card_le_card (fun g hg => by
          rcases Finset.mem_biUnion.mp hg with ⟨_, _, hg'⟩; exact (Finset.mem_filter.mp hg').1)
      · intro x₁ _ x₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
        intro g h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hfac_star : Nat.card (P.parts jstar) = Nat.card (L jstar) * Nat.card (U jstar) :=
      card_eq_card_map_mul_card_subgroupOf K (P.parts jstar)
    calc 3 * Nat.card (P.parts jstar)
        = Cstar.card * (3 * Nat.card (U jstar)) := by rw [hCstar_card, hfac_star]; ring
      _ = ∑ _x ∈ Cstar, 3 * Nat.card (U jstar) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ Cstar, (UnionJ.filter (fun g => π g = x)).card := Finset.sum_le_sum hfiber_ge
      _ ≤ UnionJ.card := hfib_sum
      _ = ∑ j ∈ J, Nat.card (P.parts j) := hUnionJ_card
  have hge_q : 3 * (Nat.card (P.parts jstar) : ℚ) ≤ ∑ j ∈ J, (Nat.card (P.parts j) : ℚ) :=
    by exact_mod_cast hWtot_ge
  have hpos : (0 : ℚ) < (Nat.card (P.parts jstar) : ℚ) := by exact_mod_cast (Nat.card_pos (α := P.parts jstar))
  linarith

/-- **Subcases 3a & 3b:** Every subgroup `B ≤ S₄ × C` where `C` is a finite abelian `2`-group
satisfies the Herzog–Schönheim Conjecture! -/
theorem satisfiesHS_subgroup_S4_mul_two_group.{u, v}
    {C : Type u} [Group C] [Finite C] (hC_comm : ∀ x y : C, x * y = y * x)
    {a : ℕ} (hC : Nat.card C = 2 ^ a)
    (B : Subgroup (Equiv.Perm (Fin 4) × C)) :
    SatisfiesHS.{u, v} B := by
  classical
  haveI : Fintype C := Fintype.ofFinite C
  haveI : Fintype B := Fintype.ofFinite B
  let fstB : B →* Equiv.Perm (Fin 4) := (MonoidHom.fst (Equiv.Perm (Fin 4)) C).comp B.subtype
  let H : Subgroup (Equiv.Perm (Fin 4)) := B.map (MonoidHom.fst (Equiv.Perm (Fin 4)) C)
  have hH_dvd : Nat.card H ∣ 24 := s4_card ▸ Subgroup.card_subgroup_dvd_card H
  by_cases hH3 : ¬ 3 ∣ Nat.card H
  · -- B is a 2-group, hence nilpotent, hence supersolvable!
    have hH_p2 : Nat.card H ∣ 2 ^ 3 := by
      have hcop : Nat.Coprime (Nat.card H) 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr hH3).symm
      exact hcop.dvd_of_dvd_mul_left (show Nat.card H ∣ 3 * 2 ^ 3 from hH_dvd)
    rcases (Nat.dvd_prime_pow Nat.prime_two).mp hH_p2 with ⟨t, _, ht⟩
    have hker_dvd : Nat.card fstB.ker ∣ 2 ^ a := by
      have hker_le : Nat.card fstB.ker ∣ Nat.card C := by
        let f : fstB.ker →* C :=
          { toFun := fun x => x.1.1.2
            map_one' := rfl
            map_mul' := fun _ _ => rfl }
        have hfinj : Function.Injective f := by
          intro x y heq
          have hx1 : x.1.1.1 = 1 := x.2
          have hy1 : y.1.1.1 = 1 := y.2
          exact Subtype.ext (Subtype.ext (Prod.ext (hx1.trans hy1.symm) heq))
        have hcard_map : Nat.card (Subgroup.map f ⊤) = Nat.card fstB.ker :=
          Nat.card_congr (Equiv.ofBijective (fun x : fstB.ker => (⟨f x, ⟨x, trivial, rfl⟩⟩ : Subgroup.map f ⊤))
            ⟨fun x y h => hfinj (congrArg Subtype.val h), fun ⟨_, y, _, rfl⟩ => ⟨y, rfl⟩⟩).symm
        rw [← hcard_map]; exact Subgroup.card_subgroup_dvd_card _
      rwa [hC] at hker_le
    rcases (Nat.dvd_prime_pow Nat.prime_two).mp hker_dvd with ⟨s, _, hs⟩
    have hB_card : Nat.card B = 2 ^ (t + s) := by
      have hsurj : Function.Surjective (fstB.rangeRestrict) := fstB.rangeRestrict_surjective
      have hrange : Nat.card fstB.range = Nat.card H := Nat.card_congr
        { toFun := fun x => ⟨x.1, by rcases x.2 with ⟨⟨y, hy⟩, hyx⟩; exact ⟨y, hy, hyx⟩⟩
          invFun := fun y => ⟨y.1, by rcases y.2 with ⟨x, hx, hxy⟩; exact ⟨⟨x, hx⟩, hxy⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have h1 := Subgroup.card_mul_index fstB.ker
      have hidx : fstB.ker.index = Nat.card fstB.range := by
        rw [Subgroup.index_eq_card]
        exact Nat.card_congr (QuotientGroup.quotientKerEquivRange fstB).toEquiv
      rw [hidx, hrange, ht, hs] at h1
      rw [← h1, pow_add, mul_comm]
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hpgrp : IsPGroup 2 B := IsPGroup.of_card hB_card
    haveI : Group.IsNilpotent B := hpgrp.isNilpotent
    exact satisfiesHS_of_isNilpotent B
  · push_neg at hH3
    by_cases hH_big : Nat.card H = 12 ∨ Nat.card H = 24
    · -- Subcase 3b: A₄ ≤ H, so K = A₄ × {1} ≤ B with B/K a 2-group!
      have hA4_le_H : alternatingGroup (Fin 4) ≤ H := by
        rcases hH_big with h12 | h24
        · have hind : H.index = 2 := by
            have := Subgroup.card_mul_index H; rw [h12, s4_card] at this; omega
          haveI : H.Normal := Subgroup.normal_of_index_eq_two hind
          have hsq : ∀ x : Equiv.Perm (Fin 4), x ^ 2 ∈ H := fun x => by
            have hq : (QuotientGroup.mk' H x) ^ 2 = 1 := by
              have := pow_natCard_eq_one (QuotientGroup.mk' H x)
              rwa [← Subgroup.index_eq_card, hind] at this
            rw [← map_pow] at hq; exact (QuotientGroup.eq_one_iff _).mp hq
          intro σ hσ
          obtain ⟨x, y, rfl⟩ := s4_even_prod_two_squares σ hσ
          exact H.mul_mem (hsq x) (hsq y)
        · have htop : H = ⊤ := Subgroup.eq_top_of_card_eq H (h24.trans s4_card.symm)
          intro σ _; rw [htop]; trivial
      have hA4_in_B : ∀ σ ∈ alternatingGroup (Fin 4), (σ, (1 : C)) ∈ B := by
        intro σ hσ
        obtain ⟨x, y, hx3, hy3, rfl⟩ := s4_even_prod_two_order3 σ hσ
        have hlift : ∀ z : Equiv.Perm (Fin 4), z ^ 3 = 1 → (z, (1 : C)) ∈ B := by
          intro z hz3
          have hz_even : z ∈ alternatingGroup (Fin 4) := by
            show Equiv.Perm.sign z = 1
            have h1 : (Equiv.Perm.sign z) ^ 3 = 1 := by rw [← map_pow, hz3, map_one]
            have h2 : Equiv.Perm.sign z = 1 ∨ Equiv.Perm.sign z = -1 := Int.units_eq_one_or _
            rcases h2 with h | h
            · exact h
            · rw [h] at h1; exact absurd h1 (by decide)
          rcases hA4_le_H hz_even with ⟨⟨z', c⟩, hB_mem, hzeq⟩
          change z' = z at hzeq; subst z'
          have hpow : ((z, c) : Equiv.Perm (Fin 4) × C) ^ (4 ^ a) ∈ B := B.pow_mem hB_mem (4 ^ a)
          have hz_pow : z ^ (4 ^ a) = z := by
            have hmod : ∀ n : ℕ, 4 ^ n % 3 = 1 := fun n => by
              induction n with
              | zero => rfl
              | succ k ihk => rw [pow_succ, Nat.mul_mod, ihk]
            have hdiv : 4 ^ a = 3 * (4 ^ a / 3) + 1 := by have := hmod a; omega
            rw [hdiv, pow_add, pow_mul, hz3, one_pow, one_mul, pow_one]
          have hc_pow : c ^ (4 ^ a) = 1 := by
            have h4 : 4 ^ a = 2 ^ a * 2 ^ a := by rw [← mul_pow]; norm_num
            rw [h4, pow_mul, ← hC, pow_natCard_eq_one c, one_pow]
          have heq : ((z, c) : Equiv.Perm (Fin 4) × C) ^ (4 ^ a) = (z, 1) := by
            exact Prod.ext hz_pow hc_pow
          rwa [heq] at hpow
        have hmul : (x, (1 : C)) * (y, (1 : C)) = (x * y, 1) := Prod.ext rfl (mul_one 1)
        rw [← hmul]; exact B.mul_mem (hlift x hx3) (hlift y hy3)
      let K : Subgroup B :=
        { carrier := {b : B | b.1.1 ∈ alternatingGroup (Fin 4) ∧ b.1.2 = 1}
          mul_mem' := fun {x y} hx hy =>
            ⟨(alternatingGroup (Fin 4)).mul_mem hx.1 hy.1, by change x.1.2 * y.1.2 = 1; rw [hx.2, hy.2, mul_one]⟩
          one_mem' := ⟨(alternatingGroup (Fin 4)).one_mem, rfl⟩
          inv_mem' := fun {x} hx =>
            ⟨(alternatingGroup (Fin 4)).inv_mem hx.1, by change x.1.2⁻¹ = 1; rw [hx.2, inv_one]⟩ }
      haveI : K.Normal := by
        constructor
        rintro x hx g
        refine ⟨(inferInstanceAs (alternatingGroup (Fin 4)).Normal).conj_mem x.1.1 hx.1 g.1.1, ?_⟩
        change g.1.2 * x.1.2 * g.1.2⁻¹ = 1
        rw [hx.2, mul_one, mul_inv_cancel]
      let eK : K ≃* alternatingGroup (Fin 4) :=
        { toFun := fun x => ⟨x.1.1.1, x.2.1⟩
          invFun := fun σ => ⟨⟨(σ.1, 1), hA4_in_B σ.1 σ.2⟩, ⟨σ.2, rfl⟩⟩
          left_inv := fun ⟨⟨⟨σ, c⟩, _⟩, ⟨_, hc1⟩⟩ => by ext; rfl; exact hc1.symm
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl }
      have hQ_p2 : ∃ r : ℕ, Nat.card (B ⧸ K) = 2 ^ r := by
        have hK_card : Nat.card K = 12 := (Nat.card_congr eK.toEquiv).trans a4_card
        have hB_dvd : Nat.card B ∣ 12 * 2 ^ (a + 1) := by
          have := Subgroup.card_subgroup_dvd_card B
          rw [Nat.card_prod, s4_card, hC] at this
          have h24 : 24 * 2 ^ a = 12 * 2 ^ (a + 1) := by rw [pow_succ]; ring
          rwa [h24] at this
        have hmul := Subgroup.card_mul_index K
        rw [Subgroup.index_eq_card, hK_card] at hmul
        rw [← hmul] at hB_dvd
        have hdvd : Nat.card (B ⧸ K) ∣ 2 ^ (a + 1) :=
          (mul_dvd_mul_iff_left (by decide : (12 : ℕ) ≠ 0)).mp hB_dvd
        rcases (Nat.dvd_prime_pow Nat.prime_two).mp hdvd with ⟨r, _, hr⟩
        exact ⟨r, hr⟩
      rcases hQ_p2 with ⟨r, hr⟩
      exact satisfiesHS_of_normal_A4_two_quotient K eK hr
    · -- Subcase 3a: |H| ∈ {3, 6} ⇒ B has a normal Sylow 3-subgroup S₃ with 2-group quotient!
      have hH_36 : Nat.card H = 3 ∨ Nat.card H = 6 := by
        have hle : Nat.card H ≤ 24 := Nat.le_of_dvd (by decide) hH_dvd
        have hpos : 0 < Nat.card H := Nat.card_pos
        interval_cases h : Nat.card H <;> simp_all
      have hker_p2 : ∃ s : ℕ, Nat.card fstB.ker = 2 ^ s := by
        have hker_le : Nat.card fstB.ker ∣ Nat.card C := by
          let f : fstB.ker →* C :=
            { toFun := fun x => x.1.1.2, map_one' := rfl, map_mul' := fun _ _ => rfl }
          have hfinj : Function.Injective f := fun x y heq =>
            Subtype.ext (Subtype.ext (Prod.ext (x.2.trans y.2.symm) heq))
          have hcard_map : Nat.card (Subgroup.map f ⊤) = Nat.card fstB.ker :=
            Nat.card_congr (Equiv.ofBijective (fun x : fstB.ker => (⟨f x, ⟨x, trivial, rfl⟩⟩ : Subgroup.map f ⊤))
              ⟨fun x y h => hfinj (congrArg Subtype.val h), fun ⟨_, y, _, rfl⟩ => ⟨y, rfl⟩⟩).symm
          rw [← hcard_map]; exact Subgroup.card_subgroup_dvd_card _
        rw [hC] at hker_le
        rcases (Nat.dvd_prime_pow Nat.prime_two).mp hker_le with ⟨s, _, hs⟩
        exact ⟨s, hs⟩
      rcases hker_p2 with ⟨s, hs⟩
      have hH_P3 : ∃ P3 : Subgroup H, P3.Normal ∧ Nat.card P3 = 3 := by
        haveI : Fintype H := Fintype.ofFinite H
        haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
        obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card (G := H) 3
          (by rw [← Nat.card_eq_fintype_card]; exact hH3)
        refine ⟨Subgroup.zpowers x, ?_, by rw [Nat.card_zpowers, hx]⟩
        rcases hH_36 with h3 | h6
        · have htop : Subgroup.zpowers x = ⊤ :=
            Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hx, h3])
          rw [htop]; infer_instance
        · have hind : (Subgroup.zpowers x).index = 2 := by
            have := Subgroup.card_mul_index (Subgroup.zpowers x)
            rw [Nat.card_zpowers, hx, h6] at this; omega
          exact Subgroup.normal_of_index_eq_two hind
      obtain ⟨P3, hP3_norm, hP3_card⟩ := hH_P3
      let πH : B →* H :=
        { toFun := fun b => ⟨b.1.1, ⟨b.1, b.2, rfl⟩⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      have hπH_surj : Function.Surjective πH := by
        rintro ⟨σ, ⟨x, hx, rfl⟩⟩; exact ⟨⟨x, hx⟩, rfl⟩
      have hπH_ker : πH.ker = fstB.ker := by
        ext b; simp only [MonoidHom.mem_ker, πH, fstB, MonoidHom.coe_mk, OneHom.coe_mk,
          MonoidHom.comp_apply, Subgroup.coe_subtype, MonoidHom.coe_fst, Subtype.ext_iff,
          OneMemClass.coe_one]
      let M : Subgroup B := P3.comap πH
      haveI : M.Normal := Subgroup.Normal.comap hP3_norm πH
      have hM_card : Nat.card M = 3 * 2 ^ s := by
        have hker_le : fstB.ker ≤ M := fun b hb => by
          show πH b ∈ P3
          have h1 : πH b = 1 := Subtype.ext hb
          rw [h1]; exact P3.one_mem
        have hfac := card_eq_card_map_mul_card_subgroupOf fstB.ker M
        have hmap_card : Nat.card (M.map (QuotientGroup.mk' fstB.ker)) = 3 := by
          let eH : (B ⧸ fstB.ker) ≃* H :=
            (QuotientGroup.quotientMulEquivOfEq hπH_ker.symm).trans
              (QuotientGroup.quotientKerEquivOfSurjective πH hπH_surj)
          have heq : (M.map (QuotientGroup.mk' fstB.ker)).map eH.toMonoidHom = P3 := by
            ext h
            simp only [Subgroup.mem_map]
            constructor
            · rintro ⟨_, ⟨b, hbM, rfl⟩, rfl⟩; exact hbM
            · intro hh
              obtain ⟨b, rfl⟩ := hπH_surj h
              exact ⟨QuotientGroup.mk' fstB.ker b, ⟨b, hh, rfl⟩, rfl⟩
          have h1 : Nat.card (M.map (QuotientGroup.mk' fstB.ker)) = Nat.card P3 := by
            rw [← heq]
            exact Nat.card_congr (Equiv.ofBijective
              (fun x : M.map (QuotientGroup.mk' fstB.ker) =>
                (⟨eH x.1, ⟨x.1, x.2, rfl⟩⟩ : (M.map (QuotientGroup.mk' fstB.ker)).map eH.toMonoidHom))
              ⟨fun a b h => Subtype.ext (eH.injective (congrArg Subtype.val h)),
               fun ⟨_, y, hy, rfl⟩ => ⟨⟨y, hy⟩, rfl⟩⟩)
          exact h1.trans hP3_card
        have hinter_card : Nat.card (M.subgroupOf fstB.ker) = 2 ^ s := by
          have htop : M.subgroupOf fstB.ker = ⊤ := by ext x; simp [Subgroup.mem_subgroupOf, hker_le x.2]
          rw [htop, Subgroup.card_top, hs]
        rw [hfac, hmap_card, hinter_card]
      -- M is abelian (central kernel of order 2^s with cyclic quotient C₃)!
      have hM_comm : ∀ x y : M, x * y = y * x := by
        haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
        obtain ⟨g, hg⟩ := (isCyclic_of_prime_card hP3_card).exists_generator
        obtain ⟨b₀, hb₀⟩ := hπH_surj g.1
        have hb₀M : b₀ ∈ M := by show πH b₀ ∈ P3; rw [hb₀]; exact g.2
        have hdecomp : ∀ x : M, ∃ k : ℤ, ∃ z ∈ fstB.ker, x.1 = b₀ ^ k * z := by
          intro x
          rcases hg ⟨πH x.1, x.2⟩ with ⟨k, hk⟩
          refine ⟨k, (b₀ ^ k)⁻¹ * x.1, ?_, by group⟩
          show ((b₀ ^ k)⁻¹ * x.1).1.1 = 1
          have h1 : πH ((b₀ ^ k)⁻¹ * x.1) = 1 := by
            rw [map_mul, map_inv, map_zpow, hb₀]
            have hval : g.1 ^ k = πH x.1 := congrArg Subtype.val hk
            rw [hval, inv_mul_cancel]
          exact congrArg Subtype.val h1
        have hker_cent : ∀ z ∈ fstB.ker, ∀ b : B, b * z = z * b := by
          intro z hz b
          have hz1 : z.1.1 = 1 := hz
          apply Subtype.ext; apply Prod.ext
          · change b.1.1 * z.1.1 = z.1.1 * b.1.1; rw [hz1, mul_one, one_mul]
          · change b.1.2 * z.1.2 = z.1.2 * b.1.2; exact hC_comm _ _
        intro x y
        rcases hdecomp x with ⟨k₁, z₁, hz₁, hx_eq⟩
        rcases hdecomp y with ⟨k₂, z₂, hz₂, hy_eq⟩
        ext1
        show x.1 * y.1 = y.1 * x.1
        rw [hx_eq, hy_eq]
        calc b₀ ^ k₁ * z₁ * (b₀ ^ k₂ * z₂)
            = b₀ ^ k₁ * (z₁ * b₀ ^ k₂) * z₂ := by group
          _ = b₀ ^ k₁ * (b₀ ^ k₂ * z₁) * z₂ := by rw [← hker_cent z₁ hz₁ (b₀ ^ k₂)]
          _ = b₀ ^ (k₁ + k₂) * (z₁ * z₂) := by rw [zpow_add]; group
          _ = b₀ ^ (k₂ + k₁) * (z₂ * z₁) := by rw [add_comm k₁ k₂, hker_cent z₁ hz₁ z₂]
          _ = b₀ ^ k₂ * (b₀ ^ k₁ * z₂) * z₁ := by rw [zpow_add]; group
          _ = b₀ ^ k₂ * (z₂ * b₀ ^ k₁) * z₁ := by rw [hker_cent z₂ hz₂ (b₀ ^ k₁)]
          _ = b₀ ^ k₂ * z₂ * (b₀ ^ k₁ * z₁) := by group
      let S3M : Subgroup M := torsionSubgroup hM_comm 3
      have hS3M_card : Nat.card S3M = 3 := torsionSubgroup_card_three hM_comm hM_card
      let S3 : Subgroup B := S3M.map M.subtype
      have hS3_card : Nat.card S3 = 3 := by
        have heq : Nat.card S3 = Nat.card S3M := Nat.card_congr
          (Equiv.ofBijective (fun x : S3M => (⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩ : S3))
            ⟨fun a b h => Subtype.ext (Subtype.ext (by simpa using h)),
             fun ⟨_, y, hy, rfl⟩ => ⟨⟨y, hy⟩, rfl⟩⟩).symm
        rw [heq, hS3M_card]
      haveI : S3.Normal := by
        constructor
        rintro x ⟨y, hy, rfl⟩ b
        have hbm : b * y.1 * b⁻¹ ∈ M := ‹M.Normal›.conj_mem y.1 y.2 b
        refine ⟨⟨b * y.1 * b⁻¹, hbm⟩, ?_, rfl⟩
        show (⟨b * y.1 * b⁻¹, hbm⟩ : M) ^ 3 = 1
        ext1; change (b * y.1 * b⁻¹) ^ 3 = 1
        rw [conj_pow]
        have hy3 : y.1 ^ 3 = 1 := congrArg Subtype.val hy
        rw [hy3, mul_one, mul_inv_cancel]
      have hQ_p2 : ∃ r : ℕ, Nat.card (B ⧸ S3) = 2 ^ r := by
        have hB_card : Nat.card B = Nat.card H * 2 ^ s := by
          have h1 := Subgroup.card_mul_index fstB.ker
          have hidx : fstB.ker.index = Nat.card H := by
            rw [Subgroup.index_eq_card]
            let eH : (B ⧸ fstB.ker) ≃* H :=
              (QuotientGroup.quotientMulEquivOfEq hπH_ker.symm).trans
                (QuotientGroup.quotientKerEquivOfSurjective πH hπH_surj)
            exact Nat.card_congr eH.toEquiv
          rw [hidx, hs] at h1; linarith
        have hmul := Subgroup.card_mul_index S3
        rw [Subgroup.index_eq_card, hS3_card, hB_card] at hmul
        rcases hH_36 with h3 | h6
        · rw [h3] at hmul; exact ⟨s, by omega⟩
        · rw [h6] at hmul; exact ⟨s + 1, by rw [pow_succ']; omega⟩
      rcases hQ_p2 with ⟨r, hr⟩
      haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      haveI : Group.IsNilpotent (B ⧸ S3) := (IsPGroup.of_card hr).isNilpotent
      have hQ_ss : IsSupersolvable (B ⧸ S3) := isSupersolvable_of_isNilpotent _ _ rfl inferInstance
      exact satisfiesHS_of_isSupersolvable (IsSupersolvable.step B S3 3 Nat.prime_three hS3_card hQ_ss)

/-- **Subcase 3c (Zero-Induction Descent!):** Every subgroup `B ≤ S₄ × C₂ × C₃` where `C₂` is a
finite abelian `2`-group and `C₃` is a finite abelian `3`-group satisfies HS! -/
theorem satisfiesHS_subgroup_S4_mul_two_three.{u, v}
    {C₂ C₃ : Type u} [Group C₂] [Finite C₂] [Group C₃] [Finite C₃]
    (hC₂_comm : ∀ x y : C₂, x * y = y * x)
    {a b : ℕ} (hC₂ : Nat.card C₂ = 2 ^ a) (hC₃ : Nat.card C₃ = 3 ^ b)
    (B : Subgroup (Equiv.Perm (Fin 4) × C₂ × C₃)) :
    SatisfiesHS.{u, v} B := by
  classical
  let π₁₂ : B →* Equiv.Perm (Fin 4) × C₂ :=
    { toFun := fun x => (x.1.1, x.1.2.1)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let Z₃ : Subgroup B := π₁₂.ker
  haveI : Z₃.Normal := MonoidHom.normal_ker π₁₂
  have hZ₃_p3 : ∃ s : ℕ, Nat.card Z₃ = 3 ^ s := by
    let f : Z₃ →* C₃ := { toFun := fun x => x.1.1.2.2, map_one' := rfl, map_mul' := fun _ _ => rfl }
    have hfinj : Function.Injective f := by
      intro x y heq
      have hx : (x.1.1.1, x.1.1.2.1) = (1, 1) := x.2
      have hy : (y.1.1.1, y.1.1.2.1) = (1, 1) := y.2
      have h1 : x.1.1.1 = y.1.1.1 := (congrArg Prod.fst hx).trans (congrArg Prod.fst hy).symm
      have h2 : x.1.1.2.1 = y.1.1.2.1 := (congrArg Prod.snd hx).trans (congrArg Prod.snd hy).symm
      exact Subtype.ext (Subtype.ext (Prod.ext h1 (Prod.ext h2 heq)))
    have hcard_map : Nat.card (Subgroup.map f ⊤) = Nat.card Z₃ :=
      Nat.card_congr (Equiv.ofBijective (fun x : Z₃ => (⟨f x, ⟨x, trivial, rfl⟩⟩ : Subgroup.map f ⊤))
        ⟨fun x y h => hfinj (congrArg Subtype.val h), fun ⟨_, y, _, rfl⟩ => ⟨y, rfl⟩⟩).symm
    have hdvd : Nat.card Z₃ ∣ 3 ^ b := hC₃ ▸ hcard_map ▸ Subgroup.card_subgroup_dvd_card _
    rcases (Nat.dvd_prime_pow Nat.prime_three).mp hdvd with ⟨s, _, hs⟩
    exact ⟨s, hs⟩
  rcases hZ₃_p3 with ⟨s, hs⟩
  let eQ : (B ⧸ Z₃) ≃* π₁₂.range := QuotientGroup.quotientKerEquivRange π₁₂
  have hQ_HS : SatisfiesHS.{u, v} (B ⧸ Z₃) :=
    satisfiesHS_of_mulEquiv eQ (satisfiesHS_subgroup_S4_mul_two_group hC₂_comm hC₂ π₁₂.range)
  by_cases hs0 : s = 0
  · have hZbot : Z₃ = ⊥ := by
      haveI : Fintype Z₃ := Fintype.ofFinite Z₃
      rw [Subgroup.eq_bot_iff_forall]
      intro x hx
      haveI : Subsingleton Z₃ := Fintype.card_le_one_iff_subsingleton.mp (by
        rw [← Nat.card_eq_fintype_card, hs, hs0, pow_zero])
      exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : Z₃) 1)
    let eB : B ≃* (B ⧸ Z₃) :=
      QuotientGroup.quotientBot.symm.trans (QuotientGroup.quotientMulEquivOfEq hZbot.symm)
    exact satisfiesHS_of_mulEquiv eB hQ_HS
  · have hs_pos : 0 < s := Nat.pos_of_ne_zero hs0
    have hQ_dvd : Nat.card (B ⧸ Z₃) ∣ 3 * 2 ^ (a + 3) := by
      rw [Nat.card_congr eQ.toEquiv]
      have hdvd := Subgroup.card_subgroup_dvd_card π₁₂.range
      rw [Nat.card_prod, s4_card, hC₂] at hdvd
      have h24 : 24 * 2 ^ a = 3 * 2 ^ (a + 3) := by rw [pow_add]; ring
      rwa [h24] at hdvd
    refine satisfiesHS_of_normal_pgroup_and_bound Z₃ 3 s Nat.prime_three hs_pos hs hQ_HS ?_
    intro ι J aJ LJ hJ hinj
    by_cases h3Q : 3 ∣ Nat.card (B ⧸ Z₃)
    · rcases h3Q with ⟨m, hm⟩
      rw [hm] at hQ_dvd
      have hm_dvd : m ∣ 2 ^ (a + 3) := (mul_dvd_mul_iff_left (by decide : (3 : ℕ) ≠ 0)).mp hQ_dvd
      rcases (Nat.dvd_prime_pow Nat.prime_two).mp hm_dvd with ⟨r, _, rfl⟩
      exact coset_union_bound_lt_three_of_card_three_mul_two_pow hm J hJ aJ LJ hinj
    · have hcop : Nat.Coprime (Nat.card (B ⧸ Z₃)) 3 :=
        (Nat.prime_three.coprime_iff_not_dvd.mpr h3Q).symm
      have hdvd2 : Nat.card (B ⧸ Z₃) ∣ 2 ^ (a + 3) := hcop.dvd_of_dvd_mul_left hQ_dvd
      rcases (Nat.dvd_prime_pow Nat.prime_two).mp hdvd2 with ⟨r, _, hr⟩
      exact coset_union_bound_lt_three_of_card_two_pow hr J hJ aJ LJ hinj

/-- Primary decomposition of any finite cyclic group into `C₂ × C₃ × C'` with `gcd(|C'|, 6) = 1`. -/
private theorem cyclic_split_two_three_coprime.{u}
    (C : Type u) [Group C] [Finite C] [IsCyclic C] :
    ∃ (C₂ C₃ C' : Subgroup C) (a b : ℕ),
      Nat.card C₂ = 2 ^ a ∧ Nat.card C₃ = 3 ^ b ∧ (Nat.card C').Coprime 6 ∧
      IsCyclic C' ∧
      Nonempty (C ≃* (C₂ × C₃) × C') := by
  classical
  let m : ℕ := Nat.card C
  have hm_pos : 0 < m := Nat.card_pos
  let a : ℕ := m.factorization 2
  let b : ℕ := m.factorization 3
  have h2a : 2 ^ a ∣ m := Nat.ordProj_dvd m 2
  have h3b : 3 ^ b ∣ m := Nat.ordProj_dvd m 3
  have hcop23 : (2 ^ a).Coprime (3 ^ b) := ((by decide : Nat.Coprime 2 3).pow_left a).pow_right b
  have h23_dvd : 2 ^ a * 3 ^ b ∣ m := hcop23.mul_dvd_of_dvd_of_dvd h2a h3b
  let m' : ℕ := m / (2 ^ a * 3 ^ b)
  have hm_eq : m = 2 ^ a * 3 ^ b * m' := (Nat.mul_div_cancel' h23_dvd).symm
  have hm'_pos : 0 < m' := Nat.div_pos (Nat.le_of_dvd hm_pos h23_dvd) (by positivity)
  have hm'_ndvd2 : ¬ 2 ∣ m' := by
    intro h2
    have hpow : 2 ^ (a + 1) ∣ m := by
      rcases h2 with ⟨k, hk⟩
      refine ⟨3 ^ b * k, ?_⟩
      rw [hm_eq, hk, pow_succ]; ring
    have hle : a + 1 ≤ m.factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (ne_of_gt hm_pos)).mp hpow
    omega
  have hm'_ndvd3 : ¬ 3 ∣ m' := by
    intro h3
    have hpow : 3 ^ (b + 1) ∣ m := by
      rcases h3 with ⟨k, hk⟩
      refine ⟨2 ^ a * k, ?_⟩
      rw [hm_eq, hk, pow_succ]; ring
    have hle : b + 1 ≤ m.factorization 3 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization (ne_of_gt hm_pos)).mp hpow
    omega
  have hm'_cop6 : m'.Coprime 6 := by
    have h2 : m'.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hm'_ndvd2).symm
    have h3 : m'.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr hm'_ndvd3).symm
    exact h2.mul_right h3
  obtain ⟨g, hg⟩ := ‹IsCyclic C›.exists_generator
  have hord_g : orderOf g = m := by
    rw [← Nat.card_zpowers]
    have htop : Subgroup.zpowers g = ⊤ := by ext x; simp [hg x]
    rw [htop, Subgroup.card_top]
  have hC_comm : ∀ x y : C, x * y = y * x := fun x y => by
    rcases hg x with ⟨i, rfl⟩; rcases hg y with ⟨j, rfl⟩
    rw [← zpow_add, ← zpow_add, add_comm]
  let C₂ : Subgroup C := Subgroup.zpowers (g ^ (3 ^ b * m'))
  let C₃ : Subgroup C := Subgroup.zpowers (g ^ (2 ^ a * m'))
  let C' : Subgroup C := Subgroup.zpowers (g ^ (2 ^ a * 3 ^ b))
  have hord_pow : ∀ d k : ℕ, 0 < k → m = d * k → orderOf (g ^ k) = d := by
    intro d k hk hmk
    rw [orderOf_pow, hord_g, hmk]
    have hgcd : Nat.gcd (d * k) k = k := Nat.gcd_eq_right ⟨d, mul_comm d k⟩
    rw [hgcd, Nat.mul_div_cancel d hk]
  have hC₂_card : Nat.card C₂ = 2 ^ a := by
    rw [Nat.card_zpowers]
    exact hord_pow (2 ^ a) (3 ^ b * m') (by positivity) (by rw [hm_eq]; ring)
  have hC₃_card : Nat.card C₃ = 3 ^ b := by
    rw [Nat.card_zpowers]
    exact hord_pow (3 ^ b) (2 ^ a * m') (by positivity) (by rw [hm_eq]; ring)
  have hC'_card : Nat.card C' = m' := by
    rw [Nat.card_zpowers]
    exact hord_pow m' (2 ^ a * 3 ^ b) (by positivity) (by rw [hm_eq]; ring)
  have hC'_cyc : IsCyclic C' :=
    ⟨⟨⟨g ^ (2 ^ a * 3 ^ b), Subgroup.mem_zpowers _⟩, fun ⟨_, k, hk⟩ => ⟨k, Subtype.ext hk⟩⟩⟩
  let φ : (C₂ × C₃) × C' →* C :=
    { toFun := fun x => x.1.1.1 * x.1.2.1 * x.2.1
      map_one' := by simp
      map_mul' := fun x y => by
        show (x.1.1.1 * y.1.1.1) * (x.1.2.1 * y.1.2.1) * (x.2.1 * y.2.1) =
          (x.1.1.1 * x.1.2.1 * x.2.1) * (y.1.1.1 * y.1.2.1 * y.2.1)
        have h1 : x.1.2.1 * y.1.1.1 = y.1.1.1 * x.1.2.1 := hC_comm _ _
        have h2 : x.2.1 * y.1.1.1 = y.1.1.1 * x.2.1 := hC_comm _ _
        have h3 : x.2.1 * y.1.2.1 = y.1.2.1 * x.2.1 := hC_comm _ _
        calc (x.1.1.1 * y.1.1.1) * (x.1.2.1 * y.1.2.1) * (x.2.1 * y.2.1)
            = x.1.1.1 * (y.1.1.1 * x.1.2.1) * (y.1.2.1 * x.2.1) * y.2.1 := by group
          _ = x.1.1.1 * (x.1.2.1 * y.1.1.1) * (x.2.1 * y.1.2.1) * y.2.1 := by rw [← h1, ← h3]
          _ = x.1.1.1 * x.1.2.1 * (y.1.1.1 * x.2.1) * y.1.2.1 * y.2.1 := by group
          _ = x.1.1.1 * x.1.2.1 * (x.2.1 * y.1.1.1) * y.1.2.1 * y.2.1 := by rw [← h2]
          _ = (x.1.1.1 * x.1.2.1 * x.2.1) * (y.1.1.1 * y.1.2.1 * y.2.1) := by group }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    rintro ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, ⟨z, hz⟩⟩ hxyz
    change x * y * z = 1 at hxyz
    have hx_ord : orderOf x ∣ 2 ^ a := hC₂_card ▸ orderOf_dvd_card_of_mem hx
    have hy_ord : orderOf y ∣ 3 ^ b := hC₃_card ▸ orderOf_dvd_card_of_mem hy
    have hz_ord : orderOf z ∣ m' := hC'_card ▸ orderOf_dvd_card_of_mem hz
    have hcop_2_3m : (2 ^ a).Coprime (3 ^ b * m') :=
      hcop23.mul_right ((Nat.Coprime.coprime_dvd_right (by decide : 2 ∣ 6) hm'_cop6).symm.pow_left a)
    have hcop_3_2m : (3 ^ b).Coprime (2 ^ a * m') :=
      hcop23.symm.mul_right ((Nat.Coprime.coprime_dvd_right (by decide : 3 ∣ 6) hm'_cop6).symm.pow_left b)
    have hcop_m_23 : m'.Coprime (2 ^ a * 3 ^ b) :=
      ((Nat.Coprime.coprime_dvd_right (by decide : 2 ∣ 6) hm'_cop6).pow_right a).mul_right
        ((Nat.Coprime.coprime_dvd_right (by decide : 3 ∣ 6) hm'_cop6).pow_right b)
    have hpow_mul_comm : ∀ (u v : C) (k : ℕ), (u * v) ^ k = u ^ k * v ^ k := by
      intro u v k
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [pow_succ, pow_succ, pow_succ, ihk]
        calc u ^ k * v ^ k * (u * v) = u ^ k * (v ^ k * u) * v := by group
          _ = u ^ k * (u * v ^ k) * v := by rw [hC_comm (v ^ k) u]
          _ = u ^ k * u * (v ^ k * v) := by group
    have hx1 : x = 1 := by
      have hpow : x ^ (3 ^ b * m') = 1 := by
        have h1 : (x * y * z) ^ (3 ^ b * m') = 1 := by rw [hxyz, one_pow]
        rw [hpow_mul_comm, hpow_mul_comm] at h1
        have hy1 : y ^ (3 ^ b * m') = 1 := by
          rw [pow_mul, orderOf_dvd_iff_pow_eq_one.mp hy_ord, one_pow]
        have hz1 : z ^ (3 ^ b * m') = 1 := by
          rw [mul_comm, pow_mul, orderOf_dvd_iff_pow_eq_one.mp hz_ord, one_pow]
        rw [hy1, hz1, mul_one, mul_one] at h1; exact h1
      have ho2 : orderOf x ∣ 3 ^ b * m' := orderOf_dvd_iff_pow_eq_one.mpr hpow
      exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (hcop_2_3m.gcd_eq_one ▸ Nat.dvd_gcd hx_ord ho2))
    have hy1 : y = 1 := by
      have hpow : y ^ (2 ^ a * m') = 1 := by
        have h1 : (x * y * z) ^ (2 ^ a * m') = 1 := by rw [hxyz, one_pow]
        rw [hpow_mul_comm, hpow_mul_comm, hx1, one_pow, one_mul] at h1
        have hz1 : z ^ (2 ^ a * m') = 1 := by
          rw [mul_comm, pow_mul, orderOf_dvd_iff_pow_eq_one.mp hz_ord, one_pow]
        rw [hz1, mul_one] at h1; exact h1
      have ho2 : orderOf y ∣ 2 ^ a * m' := orderOf_dvd_iff_pow_eq_one.mpr hpow
      exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (hcop_3_2m.gcd_eq_one ▸ Nat.dvd_gcd hy_ord ho2))
    have hz1 : z = 1 := by rw [hx1, hy1, one_mul, one_mul] at hxyz; exact hxyz
    ext <;> assumption
  have hφ_bij : Function.Bijective φ := by
    haveI : Fintype C := Fintype.ofFinite C
    haveI : Fintype C₂ := Fintype.ofFinite C₂
    haveI : Fintype C₃ := Fintype.ofFinite C₃
    haveI : Fintype C' := Fintype.ofFinite C'
    have hcard_eq : Fintype.card ((C₂ × C₃) × C') = Fintype.card C := by
      rw [Fintype.card_prod, Fintype.card_prod, ← Nat.card_eq_fintype_card,
          ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
          hC₂_card, hC₃_card, hC'_card, ← hm_eq]
    exact ⟨hφ_inj, (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hcard_eq)).mp hφ_inj⟩
  exact ⟨C₂, C₃, C', a, b, hC₂_card, hC₃_card, hC'_card ▸ hm'_cop6, hC'_cyc,
    ⟨(MulEquiv.ofBijective φ hφ_bij).symm⟩⟩

/-- **Theorem Q2 (Self-Contained Herzog–Schönheim for ALL Subgroups of `S₄ × C`):**
For EVERY finite cyclic group `C` and EVERY subgroup `Q ≤ S₄ × C`, `Q` satisfies the
Herzog–Schönheim Conjecture. -/
theorem satisfiesHS_subgroup_S4_mul_cyclic.{u, v}
    {C : Type u} [Group C] [Finite C] [IsCyclic C]
    (Q : Subgroup (Equiv.Perm (Fin 4) × C)) :
    SatisfiesHS.{u, v} Q := by
  classical
  obtain ⟨C₂, C₃, C', a, b, hC₂, hC₃, hC'_cop, hC'_cyc, ⟨eC⟩⟩ := cyclic_split_two_three_coprime C
  have hC_comm : ∀ x y : C, x * y = y * x := by
    obtain ⟨g, hg⟩ := ‹IsCyclic C›.exists_generator
    intro x y; rcases hg x with ⟨i, rfl⟩; rcases hg y with ⟨j, rfl⟩
    rw [← zpow_add, ← zpow_add, add_comm]
  have hC₂_comm : ∀ x y : C₂, x * y = y * x := fun x y => Subtype.ext (hC_comm x.1 y.1)
  letI : IsCyclic C' := hC'_cyc
  let eBig : (Equiv.Perm (Fin 4) × C) ≃* ((Equiv.Perm (Fin 4) × C₂ × C₃) × C') :=
    { toFun := fun p => ((p.1, (eC p.2).1.1, (eC p.2).1.2), (eC p.2).2)
      invFun := fun q => (q.1.1, eC.symm ((q.1.2.1, q.1.2.2), q.2))
      left_inv := fun ⟨σ, c⟩ => Prod.ext rfl (by simp)
      right_inv := fun ⟨⟨σ, x, y⟩, z⟩ => Prod.ext (Prod.ext rfl (Prod.ext (by simp) (by simp))) (by simp)
      map_mul' := fun ⟨σ₁, c₁⟩ ⟨σ₂, c₂⟩ => by
        change ((σ₁ * σ₂, (eC (c₁ * c₂)).1.1, (eC (c₁ * c₂)).1.2), (eC (c₁ * c₂)).2) =
          ((σ₁ * σ₂, (eC c₁).1.1 * (eC c₂).1.1, (eC c₁).1.2 * (eC c₂).1.2), (eC c₁).2 * (eC c₂).2)
        rw [map_mul eC c₁ c₂]; rfl }
  let Q' : Subgroup ((Equiv.Perm (Fin 4) × C₂ × C₃) × C') := Q.map eBig.toMonoidHom
  let eQQ' : Q ≃* Q' :=
    { toFun := fun x => ⟨eBig x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨eBig.symm y.1, by
        rcases y.2 with ⟨x, hx, hxy⟩
        have h1 : eBig.symm y.1 = x := by rw [← hxy]; exact eBig.symm_apply_apply x
        rwa [h1]⟩
      left_inv := fun x => Subtype.ext (eBig.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (eBig.apply_symm_apply y.1)
      map_mul' := fun x y => Subtype.ext (map_mul eBig x.1 y.1) }
  have h23_big : ∀ p ∈ (Nat.card (Equiv.Perm (Fin 4) × C₂ × C₃)).primeFactors, p = 2 ∨ p = 3 := by
    intro p hp
    have hp_p := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    rw [Nat.card_prod, Nat.card_prod, s4_card, hC₂, hC₃] at hdvd
    have h24 : 24 * (2 ^ a * 3 ^ b) = 2 ^ (a + 3) * 3 ^ (b + 1) := by rw [pow_add, pow_succ]; ring
    rw [h24] at hdvd
    rcases hp_p.dvd_mul.mp hdvd with h2 | h3
    · left; exact (Nat.prime_dvd_prime_iff_eq hp_p Nat.prime_two).mp (hp_p.dvd_of_dvd_pow h2)
    · right; exact (Nat.prime_dvd_prime_iff_eq hp_p Nat.prime_three).mp (hp_p.dvd_of_dvd_pow h3)
  have hcop : (Nat.card (Equiv.Perm (Fin 4) × C₂ × C₃)).Coprime (Nat.card C') := by
    refine Nat.coprime_of_dvd (fun p hp hp1 hp2 => ?_)
    have hmem : p ∈ (Nat.card (Equiv.Perm (Fin 4) × C₂ × C₃)).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hp1, ne_of_gt (Nat.card_pos)⟩
    have h6 : p ∣ 6 := by rcases h23_big p hmem with rfl | rfl <;> decide
    have h1 : p ∣ Nat.gcd (Nat.card C') 6 := Nat.dvd_gcd hp2 h6
    rw [hC'_cop.gcd_eq_one] at h1
    exact hp.ne_one (Nat.eq_one_of_dvd_one h1)
  let B : Subgroup (Equiv.Perm (Fin 4) × C₂ × C₃) := Q'.map (MonoidHom.fst _ _)
  let K : Subgroup C' := Q'.map (MonoidHom.snd _ _)
  have hsplit : Q' = B.prod K := subgroup_eq_prod_of_coprime hcop Q'
  let eBK : Q' ≃* (B × K) :=
    { toFun := fun x =>
        have hx : x.1 ∈ B.prod K := hsplit ▸ x.2
        (⟨x.1.1, hx.1⟩, ⟨x.1.2, hx.2⟩)
      invFun := fun y =>
        ⟨(y.1.1, y.2.1), hsplit.symm ▸ (⟨y.1.2, y.2.2⟩ : (y.1.1, y.2.1) ∈ B.prod K)⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
      map_mul' := fun _ _ => Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) }
  have hB_23 : ∀ p ∈ (Nat.card B).primeFactors, p = 2 ∨ p = 3 := fun p hp =>
    h23_big p (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      dvd_trans (Nat.dvd_of_mem_primeFactors hp) (Subgroup.card_subgroup_dvd_card B),
      ne_of_gt Nat.card_pos⟩)
  have hB_HS : SatisfiesHS.{u, v} B := satisfiesHS_subgroup_S4_mul_two_three hC₂_comm hC₂ hC₃ B
  have hK_cop : (Nat.card K).Coprime 6 :=
    Nat.Coprime.coprime_dvd_left (Subgroup.card_subgroup_dvd_card K) hC'_cop
  haveI : IsCyclic K := inferInstance
  have hBK_HS : SatisfiesHS.{u, v} (B × K) :=
    satisfiesHS_prod_cyclic_coprime_six hB_23 hB_HS hK_cop
  exact satisfiesHS_of_mulEquiv (eQQ'.trans eBK) hBK_HS

-- ==============================================================================
-- SECTION 6: CFSG OUTER-AUTOMORPHISM QUOTIENT CLASSIFICATION
-- ==============================================================================

/-- Every group of order dividing `4` is supersolvable (covers `Out(A₆) ≅ C₂ × C₂` and all its subgroups). -/
theorem isSupersolvable_of_card_dvd_four.{u}
    (Q : Type u) [Group Q] [Finite Q] (hdvd : Nat.card Q ∣ 4) :
    IsSupersolvable Q := by
  rcases (Nat.dvd_prime_pow Nat.prime_two).mp (show Nat.card Q ∣ 2 ^ 2 from hdvd) with ⟨k, _, hk⟩
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Group.IsNilpotent Q := (IsPGroup.of_card hk).isNilpotent
  exact isSupersolvable_of_isNilpotent (Nat.card Q) Q rfl inferInstance

/-- Every subgroup of `S₃ × C` (for any finite cyclic `C`) is supersolvable. -/
theorem isSupersolvable_S3_mul_cyclic.{u}
    (C : Type u) [Group C] [Finite C] [IsCyclic C] :
    IsSupersolvable (Equiv.Perm (Fin 3) × C) := by
  have hC_comm : ∀ x y : C, x * y = y * x := by
    obtain ⟨g, hg⟩ := ‹IsCyclic C›.exists_generator
    intro x y; rcases hg x with ⟨i, rfl⟩; rcases hg y with ⟨j, rfl⟩
    rw [← zpow_add, ← zpow_add, add_comm]
  let A3 : Subgroup (Equiv.Perm (Fin 3) × C) :=
    (alternatingGroup (Fin 3)).map (MonoidHom.inl (Equiv.Perm (Fin 3)) C)
  haveI : A3.Normal := by
    constructor
    rintro x ⟨σ, hσ, rfl⟩ ⟨τ, c⟩
    refine ⟨τ * σ * τ⁻¹, (inferInstanceAs (alternatingGroup (Fin 3)).Normal).conj_mem σ hσ τ, ?_⟩
    exact Prod.ext rfl (by simp)
  have hA3_card : Nat.card A3 = 3 := by
    have heq : Nat.card A3 = Nat.card (alternatingGroup (Fin 3)) := Nat.card_congr
      (Equiv.ofBijective (fun x : alternatingGroup (Fin 3) => (⟨(x.1, 1), ⟨x.1, x.2, rfl⟩⟩ : A3))
        ⟨fun a b h => Subtype.ext (by simpa using congrArg (fun z : A3 => z.1.1) h),
         fun ⟨_, y, hy, rfl⟩ => ⟨⟨y, hy⟩, rfl⟩⟩).symm
    have hs3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
    have ha3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
      have h := Subgroup.card_mul_index (alternatingGroup (Fin 3))
      rw [alternatingGroup.index_eq_two, hs3] at h; omega
    exact heq.trans ha3
  have hQ_comm : ∀ a b : (Equiv.Perm (Fin 3) × C) ⧸ A3, a * b = b * a := by
    intro a b
    rcases QuotientGroup.mk'_surjective A3 a with ⟨⟨σ₁, c₁⟩, rfl⟩
    rcases QuotientGroup.mk'_surjective A3 b with ⟨⟨σ₂, c₂⟩, rfl⟩
    rw [← map_mul, ← map_mul, ← inv_mul_eq_one, ← map_inv, ← map_mul]
    change (((σ₁ * σ₂, c₁ * c₂)⁻¹ * (σ₂ * σ₁, c₂ * c₁) : Equiv.Perm (Fin 3) × C) :
      (Equiv.Perm (Fin 3) × C) ⧸ A3) = 1
    rw [QuotientGroup.eq_one_iff]
    refine ⟨(σ₁ * σ₂)⁻¹ * (σ₂ * σ₁), ?_, ?_⟩
    · show Equiv.Perm.sign ((σ₁ * σ₂)⁻¹ * (σ₂ * σ₁)) = 1
      simp [map_mul, map_inv, mul_comm]
    · exact Prod.ext rfl (by
        change 1 = (c₁ * c₂)⁻¹ * (c₂ * c₁)
        rw [hC_comm c₂ c₁, inv_mul_cancel])
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact isSupersolvable_of_cyclic_by_abelian (Nat.card _) _ rfl
    ⟨A3, inferInstance, isCyclic_of_prime_card hA3_card, hQ_comm⟩

/-- The quotient types used in the reduction. The embedding for any particular
outer quotient must be established outside this definition. -/
inductive CFSGOutEmbedding.{u} (Q : Type u) [Group Q] [Finite Q] : Prop
  | supersolvable (h : IsSupersolvable Q) : CFSGOutEmbedding Q
  | sub_S4_mul_cyclic (C : Type u) [Group C] [Finite C] [IsCyclic C]
      (H : Subgroup (Equiv.Perm (Fin 4) × C)) (e : Nonempty (Q ≃* H)) : CFSGOutEmbedding Q

/-- The two quotient types both satisfy the Herzog–Schönheim property. -/
theorem cfsg_out_satisfiesHS.{u, v}
    {Q : Type u} [Group Q] [Finite Q] (hQ : CFSGOutEmbedding Q) :
    SatisfiesHS.{u, v} Q := by
  cases hQ with
  | supersolvable hss => exact satisfiesHS_of_isSupersolvable hss
  | sub_S4_mul_cyclic C H he =>
    rcases he with ⟨e⟩
    exact satisfiesHS_of_mulEquiv e (satisfiesHS_subgroup_S4_mul_cyclic H)

end QuotientHS

