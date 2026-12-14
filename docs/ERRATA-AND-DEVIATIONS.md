# Errata and deviations

This record compares the Lean statements with Samuil Petkov's submitted manuscript, Hexagon 2612.01969. The SHA-256 of `main.tex` is `a1a18ded19dfb375bf93d9f53095254599a3160e911dd458f8ba7dc059bbf5e2`. Locations use its LaTeX labels. Errata count demonstrated errors in mathematical assertions. Differences in scope, formulation and proof route are grouped by choice and counted once. No such error was identified in the statements compared here. The recorded dependencies of the conditional almost simple theorem and the separate $A_6$ theorem are `propext`, `Classical.choice` and `Quot.sound`.

| Source | Errata | Deviations |
| --- | ---: | ---: |
| Hexagon 2612.01969 | 0 | 4 |

## Herzog–Schönheim for finite almost simple groups

### Errata

None.

### Deviations

1. **`thm:coset-fiber`.** The paper sums over distinct proper subgroup indices. [`CosetFiberHS.coset_fiber_criterion`](../CosetFiberHS.lean) permits a finite superset of those indices when the user can prove the bound for that set. Enlarging the set by positive indices can only make the sufficient inequality harder to establish.
2. **`prop:cfsg-out`.** The text invokes the classification of finite simple groups to put the outer quotients into two families. [`QuotientHS.cfsg_out_satisfiesHS`](../QuotientHS.lean) proves the conclusion from `CFSGOutEmbedding`. This is a proof for both quotient types. The field `out_embedding` in [`ClassicalCFSGAnalyticBounds`](../AnalyticBounds.lean) supplies the classification step.
3. **`subsec:psl2` and `subsec:classical`.** The paper obtains index restrictions from the structure of the simple groups. [`ExactCertificates.cert_PSL2_all_small`](../ExactCertificates.lean) checks a numerical inequality. [`AnalyticBounds.almost_simple_PSL2_small_satisfiesHS` and `almost_simple_PSL_11_to_14_2_satisfiesHS`](../AnalyticBounds.lean) take group-order and index facts as parameters, including the minimum index or the alternatives for each proper subgroup. Applying them to concrete socles requires these facts.
4. **`thm:main` and `sec:lean`.** The paper's mathematical argument combines classification results and analytic bounds. [`AnalyticBounds.almost_simple_satisfies_HS`](../AnalyticBounds.lean) assumes `ClassicalCFSGAnalyticBounds`. Beyond the embedding in item 2, its `quantitative_bound` field requires either the $A_6$ case or a uniform supply of data satisfying the second-index criterion. The manuscript describes this formal scope explicitly in its Lean section. The statement remains conditional.

## Proof route

The [supersolvable case](../SupersolvableHS.lean) and [subgroups of the product with a cyclic group](../QuotientHS.lean) correspond to Theorems Q1 and Q2. The [alternating group argument](../ExactCertificates.lean) proves `almost_simple_A6_satisfiesHS` directly for a normal subgroup isomorphic to $A_6$ and a quotient order dividing four. These arguments use no classification hypothesis.

## Outside the comparison

The Python checks are independent of Lean. The accompanying [script](../anc/verify_cfsg_hs.py) retains the submitted tests and changes how interval endpoints are compared and how disabled assertions are handled. This record makes no finding about the external classification results or the cited analytic estimates.

## Reference-only source

The Formal Conjectures formulation of Erdős problem 274 at revision `d3f74a9a760516fac291859dc741a148ca454e8e` supplies the exact-covering interface adapted in [CosetFiberHS.lean](../CosetFiberHS.lean). The original open problem ranges over arbitrary groups.
