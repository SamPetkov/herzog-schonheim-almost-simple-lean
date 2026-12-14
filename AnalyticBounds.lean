import CosetFiberHS
import QuotientHS
import ExactCertificates

/-!
# Herzog–Schönheim for almost simple groups

The last three results require the two fields of ClassicalCFSGAnalyticBounds.
They give the conclusion for all finite almost simple groups subject to those inputs.
The preceding lemmas cover analytic estimates and families with explicit order
and subgroup-index hypotheses.
-/

open scoped BigOperators Cardinal
open CosetFiberHS QuotientHS ExactCertificates

namespace AnalyticBounds

-- ==============================================================================
-- SECTION 1: CONVEXITY OF f(y) = c₁ * y + c₂ / y & DEDUPLICATED EXCEPTIONAL SUM
-- ==============================================================================

/-- **Convexity Lemma (`rob_sub`):**
For `0 < a ≤ y ≤ b` and `c₁, c₂ ≥ 0`, the function `f(y) = c₁ * y + c₂ / y` satisfies
`f(y) ≤ max (f a) (f b)`. (Pure algebraic proof via the exact secant residual
`f(y) - ((1 - t) f(a) + t f(b)) = -c₂ (y - a)(b - y) / (a b y) ≤ 0`.) -/
theorem convex_add_div {a b y c₁ c₂ : ℝ}
    (ha : 0 < a) (hay : a ≤ y) (hyb : y ≤ b) (hc₂ : 0 ≤ c₂) :
    c₁ * y + c₂ / y ≤ max (c₁ * a + c₂ / a) (c₁ * b + c₂ / b) := by
  by_cases hab : a = b
  · have hya : y = a := le_antisymm (hab ▸ hyb) hay
    rw [hya]; exact le_max_left _ _
  · have hlt : a < b := lt_of_le_of_ne (le_trans hay hyb) hab
    have hba : 0 < b - a := sub_pos.mpr hlt
    have hy : 0 < y := lt_of_lt_of_le ha hay
    have hb : 0 < b := lt_of_lt_of_le hy hyb
    let t : ℝ := (y - a) / (b - a)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hay) (le_of_lt hba)
    have ht1 : t ≤ 1 := (div_le_one hba).mpr (by linarith)
    have h1mt : 0 ≤ 1 - t := by linarith
    have hdiff :
        (c₁ * y + c₂ / y) - ((1 - t) * (c₁ * a + c₂ / a) + t * (c₁ * b + c₂ / b)) =
        -(c₂ * (y - a) * (b - y)) / (a * b * y) := by
      dsimp only [t]
      field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt hy, ne_of_gt hba]
      ring
    have hres_nonpos : -(c₂ * (y - a) * (b - y)) / (a * b * y) ≤ 0 := by
      have hnum : 0 ≤ c₂ * (y - a) * (b - y) :=
        mul_nonneg (mul_nonneg hc₂ (sub_nonneg.mpr hay)) (sub_nonneg.mpr hyb)
      have hden : 0 < a * b * y := mul_pos (mul_pos ha hb) hy
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnum) (le_of_lt hden)
    have hsec : c₁ * y + c₂ / y ≤ (1 - t) * (c₁ * a + c₂ / a) + t * (c₁ * b + c₂ / b) := by
      linarith
    set M := max (c₁ * a + c₂ / a) (c₁ * b + c₂ / b)
    have hcomb : (1 - t) * (c₁ * a + c₂ / a) + t * (c₁ * b + c₂ / b) ≤ (1 - t) * M + t * M :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h1mt)
                 (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0)
    have hM : (1 - t) * M + t * M = M := by ring
    linarith

/-- Subgroup-order sets of `A₄`, `S₄`, and `A₅` (Dickson exceptional subgroups of `PSL(2, q)`). -/
def excSubgroupOrders : Finset ℕ :=
  ({1, 2, 3, 4, 12} : Finset ℕ) ∪
  ({1, 2, 3, 4, 6, 8, 12, 24} : Finset ℕ) ∪
  ({1, 2, 3, 4, 5, 6, 10, 12, 60} : Finset ℕ)

/-- **Deduplicated Exceptional Subgroup-Order Sum:**
`⋃_{E ∈ {A₄, S₄, A₅}} { |H| : H ≤ E } = {1, 2, 3, 4, 5, 6, 8, 10, 12, 24, 60}`,
with sum `135 ≤ 192`. -/
theorem dedup_exc_subgroup_order_sum :
    excSubgroupOrders = {1, 2, 3, 4, 5, 6, 8, 10, 12, 24, 60} ∧
    excSubgroupOrders.sum id = 135 ∧
    excSubgroupOrders.sum id ≤ 192 := by
  decide

-- ==============================================================================
-- SECTION 2: ANALYTIC RANKIN + COSET-FIBER CRITERIA
-- ==============================================================================

/-- **Rankin + Second-Index Jump Criterion:**
Combines `ExactCertificates.rankin_divisor_tail_bound`, `CosetFiberHS.phiSum_le_two_sqrt_mul`,
and `CosetFiberHS.second_index_jump_criterion`. -/
theorem rankin_coset_fiber_criterion.{u, v}
    {G : Type u} [Group G] [Fintype G] (N : Subgroup G) [N.Normal]
    (hQ : SatisfiesHS.{u, v} (G ⧸ N))
    (M : ℕ) (hM : M ≠ 0) (hdvd : Nat.card (G ⧸ N) ∣ M)
    (S₁ : Finset ℕ) (P₂ : ℕ) (hP₂ : 1 ≤ P₂)
    (hjump : ∀ K : Subgroup N, K ≠ ⊤ → K.index ∈ S₁ ∨ P₂ ≤ K.index)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (hbound :
      ((∑ d ∈ S₁, (1 : ℝ) / (d : ℝ)) +
        (P₂ : ℝ) ^ (-α) * ∏ p ∈ (Nat.card N).primeFactors, (1 - (p : ℝ) ^ (-(1 - α)))⁻¹) *
        (2 * Real.sqrt (M : ℝ)) < 1) :
    SatisfiesHS.{u, v} G := by
  let R : ℝ := (P₂ : ℝ) ^ (-α) * ∏ p ∈ (Nat.card N).primeFactors, (1 - (p : ℝ) ^ (-(1 - α)))⁻¹
  have htail : (∑ d ∈ (Nat.card N).divisors.filter (P₂ ≤ ·), (1 : ℝ) / (d : ℝ)) ≤ R :=
    rankin_divisor_tail_bound (ne_of_gt (Nat.card_pos (α := N))) hP₂ hα0 hα1
  refine second_index_jump_criterion N hQ M hM hdvd S₁ P₂ R hjump htail ?_
  intro r hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
  have hS1_nn : (0 : ℝ) ≤ ∑ d ∈ S₁, (1 : ℝ) / (d : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  have htail_nn : (0 : ℝ) ≤ ∑ d ∈ (Nat.card N).divisors.filter (P₂ ≤ ·), (1 : ℝ) / (d : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hSR_nn : (0 : ℝ) ≤ (∑ d ∈ S₁, (1 : ℝ) / (d : ℝ)) + R := by linarith
  have hphi_le : (phiSum M r : ℝ) ≤ 2 * Real.sqrt (M : ℝ) * (r : ℝ) := phiSum_le_two_sqrt_mul M r
  calc
    ((∑ d ∈ S₁, (1 : ℝ) / (d : ℝ)) + R) * (phiSum M r : ℝ)
        ≤ ((∑ d ∈ S₁, (1 : ℝ) / (d : ℝ)) + R) * (2 * Real.sqrt (M : ℝ) * (r : ℝ)) :=
          mul_le_mul_of_nonneg_left hphi_le hSR_nn
    _ = (((∑ d ∈ S₁, (1 : ℝ) / (d : ℝ)) + R) * (2 * Real.sqrt (M : ℝ))) * (r : ℝ) := by ring
    _ < 1 * (r : ℝ) := mul_lt_mul_of_pos_right hbound hr_pos
    _ = (r : ℝ) := one_mul _

/-- **Pure-Tail Rankin Coset-Fiber Criterion (`S₁ = ∅`):**
Used across all 16 Lie-type families outside the 5 classical survivors. -/
theorem rankin_pure_tail_criterion.{u, v}
    {G : Type u} [Group G] [Fintype G] (N : Subgroup G) [N.Normal]
    (hQ : SatisfiesHS.{u, v} (G ⧸ N))
    (M : ℕ) (hM : M ≠ 0) (hdvd : Nat.card (G ⧸ N) ∣ M)
    (P : ℕ) (hP : 1 ≤ P)
    (hmin : ∀ K : Subgroup N, K ≠ ⊤ → P ≤ K.index)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (hbound :
      ((P : ℝ) ^ (-α) * ∏ p ∈ (Nat.card N).primeFactors, (1 - (p : ℝ) ^ (-(1 - α)))⁻¹) *
        (2 * Real.sqrt (M : ℝ)) < 1) :
    SatisfiesHS.{u, v} G :=
  rankin_coset_fiber_criterion N hQ M hM hdvd ∅ P hP (fun K hK => Or.inr (hmin K hK))
    α hα0 hα1 (by simpa using hbound)

-- ==============================================================================
-- SECTION 3: END-TO-END CONCRETE INSTANTIATIONS FOR SURVIVORS, SPORADICS, PSL(2,q)
-- ==============================================================================

/-- Helper: every finite group of order dividing `2` satisfies `SatisfiesHS`. -/
theorem satisfiesHS_of_card_dvd_two.{u, v}
    {Q : Type u} [Group Q] [Finite Q] (hdvd : Nat.card Q ∣ 2) :
    SatisfiesHS.{u, v} Q :=
  satisfiesHS_of_isSupersolvable (isSupersolvable_of_card_dvd_four Q (dvd_trans hdvd (by decide)))

/-- End-to-end `PSL(3, 4)` almost simple theorem (`|N| = 20160`, `|G/N| ∣ 12`). -/
theorem almost_simple_PSL34_satisfiesHS.{u, v}
    {G : Type u} [Group G] [Fintype G] (N : Subgroup G) [N.Normal]
    (hQ : CFSGOutEmbedding (G ⧸ N))
    (hN : Nat.card N = 20160)
    (hdvd : Nat.card (G ⧸ N) ∣ 12)
    (hidx : ∀ K : Subgroup N, K ≠ ⊤ →
      K.index ∈ ([21, 56, 105, 120, 126, 210, 252, 280, 315] : List ℕ).toFinset ∨ 336 ≤ K.index) :
    SatisfiesHS.{u, v} G := by
  refine coset_fiber_criterion_of_dvd N (cfsg_out_satisfiesHS hQ) 12 (by decide) hdvd
    (([21, 56, 105, 120, 126, 210, 252, 280, 315] : List ℕ).toFinset ∪ (20160 : ℕ).divisors.filter (336 ≤ ·))
    ?_ cert_PSL34
  intro K hK
  rcases hidx K hK with h1 | h2
  · exact Finset.mem_union_left _ h1
  · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, by decide⟩, h2⟩)
    exact hN ▸ ⟨Nat.card K, (Subgroup.index_mul_card K).symm⟩

/-- End-to-end `M₁₂` almost simple theorem (`|N| = 95040`, `|G/N| ∣ 2`). -/
theorem almost_simple_M12_satisfiesHS.{u, v}
    {G : Type u} [Group G] [Fintype G] (N : Subgroup G) [N.Normal]
    (hN : Nat.card N = 95040)
    (hdvd : Nat.card (G ⧸ N) ∣ 2)
    (hidx : ∀ K : Subgroup N, K ≠ ⊤ → K.index ∈ ([12, 66] : List ℕ).toFinset ∨ 132 ≤ K.index) :
    SatisfiesHS.{u, v} G := by
  refine coset_fiber_criterion_of_dvd N (satisfiesHS_of_card_dvd_two hdvd) 2 (by decide) hdvd
    (([12, 66] : List ℕ).toFinset ∪ (95040 : ℕ).divisors.filter (132 ≤ ·)) ?_ cert_M12
  intro K hK
  rcases hidx K hK with h1 | h2
  · exact Finset.mem_union_left _ h1
  · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, by decide⟩, h2⟩)
    exact hN ▸ ⟨Nat.card K, (Subgroup.index_mul_card K).symm⟩

/-- End-to-end `M₂₂` almost simple theorem (`|N| = 443520`, `|G/N| ∣ 2`). -/
theorem almost_simple_M22_satisfiesHS.{u, v}
    {G : Type u} [Group G] [Fintype G] (N : Subgroup G) [N.Normal]
    (hN : Nat.card N = 443520)
    (hdvd : Nat.card (G ⧸ N) ∣ 2)
    (hidx : ∀ K : Subgroup N, K ≠ ⊤ →
      K.index ∈ ([22, 77, 176, 231, 330] : List ℕ).toFinset ∨ 462 ≤ K.index) :
    SatisfiesHS.{u, v} G := by
  refine coset_fiber_criterion_of_dvd N (satisfiesHS_of_card_dvd_two hdvd) 2 (by decide) hdvd
    (([22, 77, 176, 231, 330] : List ℕ).toFinset ∪ (443520 : ℕ).divisors.filter (462 ≤ ·)) ?_ cert_M22
  intro K hK
  rcases hidx K hK with h1 | h2
  · exact Finset.mem_union_left _ h1
  · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, by decide⟩, h2⟩)
    exact hN ▸ ⟨Nat.card K, (Subgroup.index_mul_card K).symm⟩

/-- End-to-end theorem for ALL 11 remaining `|Out(S)| = 2` sporadic simple groups and the Tits group:
`J₂`, `²F₄(2)'`, `J₃`, `HS`, `McL`, `He`, `Suz`, `O'N`, `Fi₂₂`, `HN`, and `Fi₂₄'`. -/
theorem almost_simple_sporadic_out2_satisfiesHS.{u, v}
    {G : Type u} [Group G] [Fintype G] (N : Subgroup G) [N.Normal]
    (hdvd : Nat.card (G ⧸ N) ∣ 2)
    (hcase :
      (Nat.card N = 604800 ∧ ∀ K : Subgroup N, K ≠ ⊤ → 100 ≤ K.index) ∨
      (Nat.card N = 17971200 ∧ ∀ K : Subgroup N, K ≠ ⊤ → 1600 ≤ K.index) ∨
      (Nat.card N = 50232960 ∧ ∀ K : Subgroup N, K ≠ ⊤ → 6156 ≤ K.index) ∨
      (Nat.card N = 44352000 ∧ ∀ K : Subgroup N, K ≠ ⊤ → 100 ≤ K.index) ∨
      (Nat.card N = 898128000 ∧ ∀ K : Subgroup N, K ≠ ⊤ → 275 ≤ K.index) ∨
      (Nat.card N = 4030387200 ∧ ∀ K : Subgroup N, K ≠ ⊤ → 2058 ≤ K.index) ∨
      (Nat.card N = 448345497600 ∧ ∀ K : Subgroup N, K ≠ ⊤ → 1782 ≤ K.index) ∨
      (Nat.card N = 460815505920 ∧ ∀ K : Subgroup N, K ≠ ⊤ → 122760 ≤ K.index) ∨
      (Nat.card N = 64561751654400 ∧ ∀ K : Subgroup N, K ≠ ⊤ → 3510 ≤ K.index) ∨
      (Nat.card N = 273030912000000 ∧ ∀ K : Subgroup N, K ≠ ⊤ → 1140000 ≤ K.index) ∨
      (Nat.card N = 1255205709190661721292800 ∧ ∀ K : Subgroup N, K ≠ ⊤ → 306936 ≤ K.index)) :
    SatisfiesHS.{u, v} G := by
  have hQ : SatisfiesHS.{u, v} (G ⧸ N) := satisfiesHS_of_card_dvd_two hdvd
  have hrat : ∀ (M_ord P : ℕ), Nat.card N = M_ord → (∀ K : Subgroup N, K ≠ ⊤ → P ≤ K.index) →
      (∀ r ∈ Finset.Icc 1 2,
        (∑ d ∈ M_ord.divisors.filter (P ≤ ·), (1 : ℚ) / (d : ℚ)) * phiSum 2 r < (r : ℚ)) →
      SatisfiesHS.{u, v} G := by
    intro M_ord P hN hmin hcert
    refine coset_fiber_criterion_of_dvd N hQ 2 (by decide) hdvd (M_ord.divisors.filter (P ≤ ·)) ?_ hcert
    intro K hK
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, ?_⟩, hmin K hK⟩
    · exact hN ▸ ⟨Nat.card K, (Subgroup.index_mul_card K).symm⟩
    · exact hN ▸ ne_of_gt (Nat.card_pos (α := N))
  have hreal : ∀ (M_ord P : ℕ), Nat.card N = M_ord → (∀ K : Subgroup N, K ≠ ⊤ → P ≤ K.index) →
      (∀ r ∈ Finset.Icc 1 2,
        (∑ d ∈ M_ord.divisors.filter (P ≤ ·), (1 : ℝ) / (d : ℝ)) * (phiSum 2 r : ℝ) < (r : ℝ)) →
      SatisfiesHS.{u, v} G := by
    intro M_ord P hN hmin hcert
    refine second_index_jump_criterion N hQ 2 (by decide) hdvd ∅ P
      (∑ d ∈ M_ord.divisors.filter (P ≤ ·), (1 : ℝ) / (d : ℝ))
      (fun K hK => Or.inr (hmin K hK)) (by rw [hN]) ?_
    simpa using hcert
  rcases hcase with ⟨hN, hmin⟩ | ⟨hN, hmin⟩ | ⟨hN, hmin⟩ | ⟨hN, hmin⟩ | ⟨hN, hmin⟩ |
    ⟨hN, hmin⟩ | ⟨hN, hmin⟩ | ⟨hN, hmin⟩ | ⟨hN, hmin⟩ | ⟨hN, hmin⟩ | ⟨hN, hmin⟩
  · exact hrat _ _ hN hmin cert_J2
  · exact hrat _ _ hN hmin cert_Tits
  · exact hrat _ _ hN hmin cert_J3
  · exact hrat _ _ hN hmin cert_HS
  · exact hrat _ _ hN hmin cert_McL
  · exact hreal _ _ hN hmin cert_He
  · exact hreal _ _ hN hmin cert_Suz
  · exact hreal _ _ hN hmin cert_ON
  · exact hreal _ _ hN hmin cert_Fi22
  · exact hreal _ _ hN hmin cert_HN
  · exact hreal _ _ hN hmin cert_Fi24p

/-- End-to-end Second-Index Jump theorem for `PSL(11, 2)`, `PSL(12, 2)`, `PSL(13, 2)`, `PSL(14, 2)`. -/
theorem almost_simple_PSL_11_to_14_2_satisfiesHS.{u, v}
    {G : Type u} [Group G] [Fintype G] (N : Subgroup G) [N.Normal]
    (hdvd : Nat.card (G ⧸ N) ∣ 2)
    (hcase :
      (Nat.card N = psl2nOrder 11 ∧ ∀ K : Subgroup N, K ≠ ⊤ → K.index = 2047 ∨ 698027 ≤ K.index) ∨
      (Nat.card N = psl2nOrder 12 ∧ ∀ K : Subgroup N, K ≠ ⊤ → K.index = 4095 ∨ 2794155 ≤ K.index) ∨
      (Nat.card N = psl2nOrder 13 ∧ ∀ K : Subgroup N, K ≠ ⊤ → K.index = 8191 ∨ 11180715 ≤ K.index) ∨
      (Nat.card N = psl2nOrder 14 ∧ ∀ K : Subgroup N, K ≠ ⊤ → K.index = 16383 ∨ 44731051 ≤ K.index)) :
    SatisfiesHS.{u, v} G := by
  have hQ : SatisfiesHS.{u, v} (G ⧸ N) := satisfiesHS_of_card_dvd_two hdvd
  rcases hcase with ⟨hN, hidx⟩ | ⟨hN, hidx⟩ | ⟨hN, hidx⟩ | ⟨hN, hidx⟩
  · refine second_index_jump_criterion N hQ 2 (by decide) hdvd {2047} 698027
      (∑ d ∈ (psl2nOrder 11).divisors.filter (698027 ≤ ·), (1 : ℝ) / (d : ℝ))
      (fun K hK => by simpa using hidx K hK) (by rw [hN]) ?_
    simpa using cert_PSL_11_2
  · refine second_index_jump_criterion N hQ 2 (by decide) hdvd {4095} 2794155
      (∑ d ∈ (psl2nOrder 12).divisors.filter (2794155 ≤ ·), (1 : ℝ) / (d : ℝ))
      (fun K hK => by simpa using hidx K hK) (by rw [hN]) ?_
    simpa using cert_PSL_12_2
  · refine second_index_jump_criterion N hQ 2 (by decide) hdvd {8191} 11180715
      (∑ d ∈ (psl2nOrder 13).divisors.filter (11180715 ≤ ·), (1 : ℝ) / (d : ℝ))
      (fun K hK => by simpa using hidx K hK) (by rw [hN]) ?_
    simpa using cert_PSL_13_2
  · refine second_index_jump_criterion N hQ 2 (by decide) hdvd {16383} 44731051
      (∑ d ∈ (psl2nOrder 14).divisors.filter (44731051 ≤ ·), (1 : ℝ) / (d : ℝ))
      (fun K hK => by simpa using hidx K hK) (by rw [hN]) ?_
    simpa using cert_PSL_14_2

/-- End-to-end theorem for ALL 32 small `PSL(2, q)` (`q = p^f ∈ [7, 105] \ {9}`). -/
theorem almost_simple_PSL2_small_satisfiesHS.{u, v}
    {G : Type u} [Group G] [Fintype G] (N : Subgroup G) [N.Normal]
    (hQ : CFSGOutEmbedding (G ⧸ N))
    (p f : ℕ) (hp : p.Prime) (hf : 0 < f)
    (hq7 : 7 ≤ p ^ f) (hq105 : p ^ f ≤ 105) (hq9 : p ^ f ≠ 9)
    (hN : Nat.card N = psl2Order (p ^ f))
    (hdvd : Nat.card (G ⧸ N) ∣ psl2OutOrder p f)
    (hmin : ∀ K : Subgroup N, K ≠ ⊤ → psl2MinDeg (p ^ f) ≤ K.index) :
    SatisfiesHS.{u, v} G := by
  have hM_ne : psl2OutOrder p f ≠ 0 := by
    unfold psl2OutOrder
    exact Nat.mul_ne_zero (Nat.gcd_ne_zero_left (by decide)) (ne_of_gt hf)
  refine coset_fiber_criterion_of_dvd N (cfsg_out_satisfiesHS hQ) (psl2OutOrder p f) hM_ne hdvd
    ((psl2Order (p ^ f)).divisors.filter (psl2MinDeg (p ^ f) ≤ ·)) ?_
    (cert_PSL2_all_small p f hp hf hq7 hq105 hq9)
  intro K hK
  refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, ?_⟩, hmin K hK⟩
  · exact hN ▸ ⟨Nat.card K, (Subgroup.index_mul_card K).symm⟩
  · exact hN ▸ ne_of_gt (Nat.card_pos (α := N))

-- ==============================================================================
-- SECTION 4: MASTER ASSEMBLY THEOREM FOR ALL FINITE ALMOST SIMPLE GROUPS
-- ==============================================================================

/-- A finite group `G` is **almost simple** with socle `S` if `S ◁ G`, `S` is non-abelian simple,
and `C_G(S) = 1` (equivalently `S ≤ G ≤ Aut(S)`). -/
structure IsAlmostSimple {G : Type*} [Group G] (S : Subgroup G) : Prop where
  normal : S.Normal
  simple : IsSimpleGroup S
  nonabelian : ¬ ∀ x y : S, x * y = y * x
  centralizer_bot : Subgroup.centralizer (S : Set G) = ⊥

/-- The classification and quantitative estimates assumed by the final reduction.
The quotient property is proved separately for both families in CFSGOutEmbedding. -/
structure ClassicalCFSGAnalyticBounds.{u} : Prop where
  out_embedding : ∀ (G : Type u) [Group G] [Fintype G] (S : Subgroup G) (hAS : IsAlmostSimple S),
    letI : S.Normal := hAS.normal
    CFSGOutEmbedding (G ⧸ S)
  quantitative_bound : ∀ (G : Type u) [Group G] [Fintype G] (S : Subgroup G) (hAS : IsAlmostSimple S),
    letI : S.Normal := hAS.normal
    (Nonempty (S ≃* alternatingGroup (Fin 6)) ∧ Nat.card (G ⧸ S) ∣ 4) ∨
    (∃ (M : ℕ) (S₁ : Finset ℕ) (P₂ : ℕ) (R : ℝ),
      M ≠ 0 ∧ Nat.card (G ⧸ S) ∣ M ∧
      (∀ K : Subgroup S, K ≠ ⊤ → K.index ∈ S₁ ∨ P₂ ≤ K.index) ∧
      (∑ d ∈ (Nat.card S).divisors.filter (P₂ ≤ ·), (1 : ℝ) / (d : ℝ)) ≤ R ∧
      (∀ r ∈ Finset.Icc 1 M, ((∑ d ∈ S₁, (1 : ℝ) / (d : ℝ)) + R) * (phiSum M r : ℝ) < (r : ℝ)))

/-- The Herzog–Schönheim property for finite almost simple groups,
conditional on ClassicalCFSGAnalyticBounds. -/
theorem almost_simple_satisfies_HS.{u, v}
    (hCFSG : ClassicalCFSGAnalyticBounds.{u})
    {G : Type u} [Group G] [Fintype G] (S : Subgroup G) (hAS : IsAlmostSimple S) :
    SatisfiesHS.{u, v} G := by
  letI : S.Normal := hAS.normal
  rcases hCFSG.quantitative_bound G S hAS with ⟨⟨e⟩, hdvd4⟩ | ⟨M, S₁, P₂, R, hM, hdvd, hjump, htail, hbound⟩
  · exact almost_simple_A6_satisfiesHS S e hdvd4
  · have hQ : SatisfiesHS.{u, v} (G ⧸ S) :=
      cfsg_out_satisfiesHS (hCFSG.out_embedding G S hAS)
    exact second_index_jump_criterion S hQ M hM hdvd S₁ P₂ R hjump htail hbound

/-- Direct corollary matching `Erdos274.herzog_schonheim` from `FormalConjectures/ErdosProblems/274.lean`. -/
theorem almost_simple_erdos_274_herzog_schonheim.{u, v}
    (hCFSG : ClassicalCFSGAnalyticBounds.{u})
    {G : Type u} [Group G] [Fintype G] (S : Subgroup G) (hAS : IsAlmostSimple S)
    (hG : 1 < ENat.card G) {ι : Type v} [Fintype ι] (hι : 1 < Fintype.card ι)
    (P : ErdosExactCovering G ι) :
    ∃ i j : ι, i ≠ j ∧ (P.parts i).index = (P.parts j).index :=
  equiv_erdos_274_herzog_schonheim (almost_simple_satisfies_HS hCFSG S hAS) hG hι P

/-- Direct corollary matching `Erdos274.erdos_274` (equal subgroup cardinality) from
`FormalConjectures/ErdosProblems/274.lean`. -/
theorem almost_simple_erdos_274_card.{u, v}
    (hCFSG : ClassicalCFSGAnalyticBounds.{u})
    {G : Type u} [Group G] [Fintype G] (S : Subgroup G) (hAS : IsAlmostSimple S)
    (hG : 1 < ENat.card G) {ι : Type v} [Fintype ι] (hι : 1 < Fintype.card ι)
    (P : ErdosExactCovering G ι) :
    ∃ i j : ι, i ≠ j ∧ #(P.parts i) = #(P.parts j) :=
  equiv_erdos_274_card (almost_simple_satisfies_HS hCFSG S hAS) hG hι P

end AnalyticBounds
