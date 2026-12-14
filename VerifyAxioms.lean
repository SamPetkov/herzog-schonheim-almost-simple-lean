import CosetFiberHS
import SupersolvableHS
import QuotientHS
import ExactCertificates
import AnalyticBounds

/-!
# Axiom audit

Print the dependencies of all 113 exported theorems. The permitted axioms
are propext, Classical.choice and Quot.sound. These reports do not discharge
explicit hypotheses of the printed theorems.
-/

-- CosetFiberHS (18 public theorems)
#print axioms CosetFiberHS.satisfiesHS_change_univ
#print axioms CosetFiberHS.satisfiesHS_of_mulEquiv
#print axioms CosetFiberHS.satisfiesHS_of_subsingleton
#print axioms CosetFiberHS.equiv_erdos_274_herzog_schonheim
#print axioms CosetFiberHS.equiv_erdos_274_card
#print axioms CosetFiberHS.phiSum_mono_dvd
#print axioms CosetFiberHS.phiSum_le_card_divisors_mul
#print axioms CosetFiberHS.card_divisors_le_two_sqrt
#print axioms CosetFiberHS.phiSum_le_two_sqrt_mul
#print axioms CosetFiberHS.card_eq_card_map_mul_card_subgroupOf
#print axioms CosetFiberHS.index_mul_eq_quotient_mul_inter
#print axioms CosetFiberHS.coset_fiber_criterion
#print axioms CosetFiberHS.second_index_jump_criterion
#print axioms CosetFiberHS.nat_cert_to_rat
#print axioms CosetFiberHS.mem_mulList_of_dvd
#print axioms CosetFiberHS.mem_primePowList
#print axioms CosetFiberHS.list_cert_to_rat
#print axioms CosetFiberHS.coset_fiber_criterion_of_dvd

-- SupersolvableHS (27 public theorems — Theorem Q1: ALL finite supersolvable groups, eliminates BFF 1987)
#print axioms QuotientHS.eulerProd_one
#print axioms QuotientHS.eulerProd_pos
#print axioms QuotientHS.eulerProd_mul_of_coprime
#print axioms QuotientHS.eulerProd_prime_pow
#print axioms QuotientHS.prod_primes_lt_le_pred
#print axioms QuotientHS.eulerProd_lt_of_primeFactors_lt
#print axioms QuotientHS.sum_prime_pow_lt
#print axioms QuotientHS.hasHallTower_of_mulEquiv
#print axioms QuotientHS.coset_union_bound_of_hasHallTower
#print axioms QuotientHS.coset_union_bound_strict_of_hasHallTower
#print axioms QuotientHS.satisfiesHS_of_normal_pgroup_and_bound
#print axioms QuotientHS.hasHallTower_of_normal_sylow
#print axioms QuotientHS.hasSupersolvableTower_to_hasHallTower
#print axioms QuotientHS.satisfiesHS_of_hasSupersolvableTower
#print axioms QuotientHS.isSupersolvable_of_mulEquiv
#print axioms QuotientHS.isSupersolvable_quotient
#print axioms QuotientHS.isSupersolvable_subgroup
#print axioms QuotientHS.exists_unique_sylow_of_prime_normal_lt
#print axioms QuotientHS.exists_max_primeFactor
#print axioms QuotientHS.isSupersolvable_hasSupersolvableTower
#print axioms QuotientHS.satisfiesHS_of_isSupersolvable
#print axioms QuotientHS.isSupersolvable_of_commGroup
#print axioms QuotientHS.satisfiesHS_of_commGroup
#print axioms QuotientHS.isSupersolvable_of_cyclic_by_abelian
#print axioms QuotientHS.satisfiesHS_of_cyclic_by_abelian
#print axioms QuotientHS.isSupersolvable_of_isNilpotent
#print axioms QuotientHS.satisfiesHS_of_isNilpotent

-- QuotientHS (15 public theorems — Theorem Q2: ALL subgroups Q ≤ S₄ × C, eliminates Menon Nov 2026)
#print axioms QuotientHS.card_coset_inter_le_gcd
#print axioms QuotientHS.sum_card_le_card_biUnion_add_inter
#print axioms QuotientHS.coset_union_bound_lt_three_of_card_two_pow
#print axioms QuotientHS.coset_union_bound_lt_three_of_card_three_mul_two_pow
#print axioms QuotientHS.two_three_coset_union_lt_four
#print axioms QuotientHS.vanishing_root_sum_ge_five
#print axioms QuotientHS.subgroup_eq_prod_of_coprime
#print axioms QuotientHS.satisfiesHS_prod_cyclic_coprime_six
#print axioms QuotientHS.satisfiesHS_of_normal_A4_two_quotient
#print axioms QuotientHS.satisfiesHS_subgroup_S4_mul_two_group
#print axioms QuotientHS.satisfiesHS_subgroup_S4_mul_two_three
#print axioms QuotientHS.satisfiesHS_subgroup_S4_mul_cyclic
#print axioms QuotientHS.isSupersolvable_of_card_dvd_four
#print axioms QuotientHS.isSupersolvable_S3_mul_cyclic
#print axioms QuotientHS.cfsg_out_satisfiesHS

-- ExactCertificates (39 public theorems — unconditional A₆ + Rankin + PSL(3,4) + 13 sporadics/Tits + PSL(11..14,2) + 32 PSL(2,q))
#print axioms ExactCertificates.alternatingGroup_fin6_card
#print axioms ExactCertificates.alternatingGroup_fin6_isSimpleGroup
#print axioms ExactCertificates.alternatingGroup_fin6_index_ge_six
#print axioms ExactCertificates.normalizer_order5_card_le_ten
#print axioms ExactCertificates.alternatingGroup_fin6_proper_index_mem
#print axioms ExactCertificates.cert_A6
#print axioms ExactCertificates.almost_simple_A6_satisfiesHS
#print axioms ExactCertificates.sum_divisors_eq_prod_primeFactors
#print axioms ExactCertificates.rankin_divisor_tail_finite
#print axioms ExactCertificates.rankin_divisor_tail_bound
#print axioms ExactCertificates.rankin_hybrid_rat_cert
#print axioms ExactCertificates.phiSum_ratio_bound_2
#print axioms ExactCertificates.phiSum_ratio_bound_3
#print axioms ExactCertificates.phiSum_ratio_bound_4
#print axioms ExactCertificates.phiSum_ratio_bound_5
#print axioms ExactCertificates.phiSum_ratio_bound_6
#print axioms ExactCertificates.phiSum_ratio_bound_8
#print axioms ExactCertificates.phiSum_ratio_bound_12
#print axioms ExactCertificates.sum_divisors_filter_le_sumTailFac
#print axioms ExactCertificates.exact_div_tail_cert
#print axioms ExactCertificates.cert_PSL34
#print axioms ExactCertificates.cert_M12
#print axioms ExactCertificates.cert_M22
#print axioms ExactCertificates.cert_J2
#print axioms ExactCertificates.cert_Tits
#print axioms ExactCertificates.cert_J3
#print axioms ExactCertificates.cert_HS
#print axioms ExactCertificates.cert_McL
#print axioms ExactCertificates.cert_PSL2_all_small
#print axioms ExactCertificates.cert_He
#print axioms ExactCertificates.cert_Suz
#print axioms ExactCertificates.cert_ON
#print axioms ExactCertificates.cert_Fi22
#print axioms ExactCertificates.cert_HN
#print axioms ExactCertificates.cert_Fi24p
#print axioms ExactCertificates.cert_PSL_11_2
#print axioms ExactCertificates.cert_PSL_12_2
#print axioms ExactCertificates.cert_PSL_13_2
#print axioms ExactCertificates.cert_PSL_14_2

-- AnalyticBounds (14 public theorems — convexity + dedup 135 ≤ 192 + Rankin criteria + master assembly + Erdős #274)
#print axioms AnalyticBounds.convex_add_div
#print axioms AnalyticBounds.dedup_exc_subgroup_order_sum
#print axioms AnalyticBounds.rankin_coset_fiber_criterion
#print axioms AnalyticBounds.rankin_pure_tail_criterion
#print axioms AnalyticBounds.satisfiesHS_of_card_dvd_two
#print axioms AnalyticBounds.almost_simple_PSL34_satisfiesHS
#print axioms AnalyticBounds.almost_simple_M12_satisfiesHS
#print axioms AnalyticBounds.almost_simple_M22_satisfiesHS
#print axioms AnalyticBounds.almost_simple_sporadic_out2_satisfiesHS
#print axioms AnalyticBounds.almost_simple_PSL_11_to_14_2_satisfiesHS
#print axioms AnalyticBounds.almost_simple_PSL2_small_satisfiesHS
#print axioms AnalyticBounds.almost_simple_satisfies_HS
#print axioms AnalyticBounds.almost_simple_erdos_274_herzog_schonheim
#print axioms AnalyticBounds.almost_simple_erdos_274_card
