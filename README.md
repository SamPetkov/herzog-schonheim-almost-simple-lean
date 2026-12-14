# Coset partitions in finite almost simple groups

**Samuil Petkov** · Department of Physics, École normale supérieure, Université PSL

Lean companion to [Hexagon 2612.01969](https://hexagonmath.org/2612.01969), *Complete Resolution of the Herzog–Schönheim Conjecture (Erdős Problem #274) for All Finite Almost Simple Groups*. The author describes the work as primarily AI-generated.

If finitely many left cosets partition a group and at least two cosets occur, must two of their subgroups have the same index? This is the [Herzog–Schönheim question](https://www.erdosproblems.com/274).

**The general almost simple case is conditional in Lean.** The proof of `AnalyticBounds.almost_simple_satisfies_HS` takes two explicit inputs through [`ClassicalCFSGAnalyticBounds`](AnalyticBounds.lean). One describes the possible quotients by the simple normal subgroup. The other supplies subgroup-index and divisor-sum estimates, with a separate alternative for the alternating group on six letters. Proving this record for every finite almost simple group remains outside the Lean development.

## The reduction

Let $N$ be a normal subgroup of a finite group $G$ and let $m$ be its index. Assume the answer to the question is positive for $G/N$. List the distinct indices of proper subgroups of $N$ in a finite set $D$. It suffices to check the following inequality for every integer $r$ from $1$ to $m$.

$$
\left(\sum_{d\in D}\frac1d\right)\left(\sum_{\substack{t\mid m\\t\le r}}t\right) \lt r
\qquad (1\le r\le m).
$$

The first factor limits the mass that cosets meeting a fixed fiber of $G\to G/N$ can contribute. The second counts the possible quotient contributions with their multiplicities. For the alternating group $A_6$ the list in [ExactCertificates.lean](ExactCertificates.lean) gives $11/20$ for the first factor. If $m$ divides four, the second factor divided by $r$ is at most $7/4$. The product is at most $77/80$.

| File | Result to inspect |
| --- | --- |
| [CosetFiberHS.lean](CosetFiberHS.lean) | `coset_fiber_criterion` and `second_index_jump_criterion` prove the reduction and a version with a separate estimate for large indices. |
| [SupersolvableHS.lean](SupersolvableHS.lean) | `satisfiesHS_of_isSupersolvable` proves Theorem Q1 by descent through a Sylow tower. |
| [QuotientHS.lean](QuotientHS.lean) | `satisfiesHS_subgroup_S4_mul_cyclic` proves Theorem Q2 for every subgroup of $S_4\times C$ with $C$ finite cyclic. |
| [ExactCertificates.lean](ExactCertificates.lean) | `almost_simple_A6_satisfiesHS` needs only a normal subgroup isomorphic to $A_6$ and a quotient of order dividing four. It uses neither field of the general hypothesis record. |
| [AnalyticBounds.lean](AnalyticBounds.lean) | The final reduction combines the quotient theorems with the numerical criteria. Its corollaries express the conclusion as equality of two indices or of two subgroup cardinalities. |

## Build and inspect

Install [elan](https://github.com/leanprover/elan) and Git. The [toolchain](lean-toolchain) selects Lean 4.27.0. The [manifest](lake-manifest.json) pins Mathlib v4.27.0 to `a3a10db0e9d66acbebf76c5e6a135066525ac900` and its transitive dependencies.

```sh
lake exe cache get
lake build
lake env lean VerifyAxioms.lean
```

[VerifyAxioms.lean](VerifyAxioms.lean) lists the dependencies of 113 named theorems. Each set should be contained in `propext`, `Classical.choice` and `Quot.sound`. The command displays dependencies. The two inputs to the final theorem are parameters of its statement, so they do not appear in the axiom lists.

## Optional arithmetic check

With Python 3.12 or later in a virtual environment, run

```sh
python -m pip install -r anc/requirements.txt
python anc/verify_cfsg_hs.py
```

The [script](anc/verify_cfsg_hs.py) checks numerical estimates using exact rationals and interval arithmetic. It writes `anc/verification_summary.json`. This copy compares finite interval endpoints as exact rationals and refuses to run with assertions disabled. Its summary matched the submitted JSON, SHA-256 `2017c11bfd738e5763e1643eb48460b3c23e51855dfdae13a2819c02eae1f7af`. The code assumes the supplied group data. It neither proves the classification of finite simple groups nor supplies Lean proofs of the two remaining inputs.

## Errata and deviations

The [comparison with Hexagon 2612.01969](docs/ERRATA-AND-DEVIATIONS.md) records **0 errata and 4 deviations**. The formal criterion accepts a finite set containing all proper subgroup indices. Several family-specific theorems require the relevant index bounds as hypotheses. The final theorem also requires the quotient classification.

## Attribution and reuse

Cite Samuil Petkov, Hexagon 2612.01969, together with the revision of this companion used. The submitted paper and its ancillary script carry [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). [CosetFiberHS.lean](CosetFiberHS.lean) adapts the [Formal Conjectures interface for problem 274](https://github.com/google-deepmind/formal-conjectures/blob/d3f74a9a760516fac291859dc741a148ca454e8e/FormalConjectures/ErdosProblems/274.lean), copyright 2025 The Formal Conjectures Authors, under the [Apache License 2.0](licenses/Apache-2.0.txt). The adaptation uses local names and a second representation of exact coverings. This snapshot specifies no separate license for the original Lean contributions. Third-party dependencies retain their respective licenses.
