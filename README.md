# Generic Modules over Finitely Presented Algebras of Infinite Representation Type

Lean 4 (`leanprover/lean4:v4.35.0-rc2`) formalization and companion paper answering
[MathOverflow question 500099](https://mathoverflow.net/questions/500099) (posed by `kevkev1695`,
September 2025) in the negative across every type universe `u`, and establishing a complete
endofinite module classification for a family of affine-shift truncated Leavitt algebras together
with the complementary positive theorem for infinite-dimensional left Ore domains.

## Overview

For an associative unital algebra `A` over a field `k`, a left `A`-module `M` is *endofinite* if it
has finite composition length over its endomorphism ring `End_A(M)`, and *generic* if it is
indecomposable, infinite-dimensional over `k`, and endofinite. MathOverflow question 500099 asks
whether every finitely presented `k`-algebra of infinite representation type over an infinite field
`k` admits a generic left module.

To every injective affine height-shift datum `P = (alpha, beta, sigma)` over an arbitrary field `k`
(`alpha` a unit of `k`, `beta` in `k`, and `sigma : Int -> k` injective with
`alpha * sigma(n) + beta = sigma(n + 1)`), we associate a finitely presented `k`-algebra
`ShiftLeavitt P` on `5` generators with `12` distinct defining relations combining common-domain
binary partial-isometry relations with affine height-shift and leaf-annihilation relations. This
specializes to an integer-coefficient algebra `TruncatedLeavitt k` over every field of
characteristic zero and to a multiplicative algebra `MultTruncatedLeavitt zeta hzeta` for any unit
`zeta` of infinite multiplicative order, covering every non-locally-finite field (every field of
characteristic zero and every field of positive characteristic `p` not algebraic over `F_p`,
including `F_p(X)` and its algebraic closure for every prime `p`). Whether a counterexample exists
over an infinite locally finite field (an infinite subfield of the algebraic closure of `F_p`)
remains open and is discussed in Remark 1.6 of the companion paper.

## Selected Formalized Results

All public definitions and theorems live in `Mathoverflow500099.lean` (`5,368` lines, `56` public
definitions, abbreviations, and structures, `12` public instances, `50` public theorems, `89`
supporting lemmas, and `30` private declarations):

- [`Mathoverflow500099.ShiftLeavitt.isFinitelyPresented`](Mathoverflow500099.lean#L364) and
  [`Mathoverflow500099.card_shiftLeavittRelSet`](Mathoverflow500099.lean#L4019): `ShiftLeavitt P`
  is finitely presented over `k` by `5` generators and `12` distinct defining relations.
- [`Mathoverflow500099.treeRep_surjective`](Mathoverflow500099.lean#L1363),
  [`Mathoverflow500099.isSimpleModule_treeModule`](Mathoverflow500099.lean#L1388),
  [`Mathoverflow500099.treeModule_end_algEquiv`](Mathoverflow500099.lean#L1468),
  [`Mathoverflow500099.hasInfiniteRepresentationType`](Mathoverflow500099.lean#L1516), and
  [`Mathoverflow500099.endCompositionSeries_treeModule`](Mathoverflow500099.lean#L4354): for every
  `m >= 1`, the complete binary-tree module `TreeModule P m` has dimension `2^m - 1`, surjective
  representation onto `End_k(S_m)`, endomorphism algebra isomorphic to `k`, and exact endolength
  `2^m - 1`, giving infinitely many pairwise non-isomorphic finite-dimensional simple modules.
- [`Mathoverflow500099.specPoly_annihilate_of_endofinite`](Mathoverflow500099.lean#L2626),
  [`Mathoverflow500099.specPoly_module_linearEquiv`](Mathoverflow500099.lean#L3399),
  [`Mathoverflow500099.isEndofinite_iff_exists_specPoly_annihilate`](Mathoverflow500099.lean#L4473),
  and
  [`Mathoverflow500099.two_pow_sub_one_le_endCompositionSeries_length`](Mathoverflow500099.lean#L4755):
  a left `ShiftLeavitt P`-module is endofinite if and only if it is annihilated by a spectral
  polynomial `P_N(z)`, with `N = max L 1` for endolength `L`, canonical tree-isotypic direct-product
  decomposition, and sharp depth bound `2^(t + 1) - 1 <= L` on nonzero root spaces.
- [`Mathoverflow500099.isSemisimpleModule_of_endofinite`](Mathoverflow500099.lean#L3566),
  [`Mathoverflow500099.indecomposable_endofinite_iff`](Mathoverflow500099.lean#L3669),
  [`Mathoverflow500099.not_exists_genericModule_shiftLeavitt`](Mathoverflow500099.lean#L3696),
  [`Mathoverflow500099.finiteDimensional_shortExact_splits`](Mathoverflow500099.lean#L3719), and
  [`Mathoverflow500099.not_isStronglyUnbounded_shiftLeavitt`](Mathoverflow500099.lean#L3775):
  automatic semisimplicity of endofinite and finite-dimensional modules, classification of
  indecomposables as the tree modules `S_m`, nonexistence of generic modules, splitting of
  finite-dimensional extensions, and failure of strongly unbounded representation type.
- [`Mathoverflow500099.not_isNoetherianRing_shiftLeavitt`](Mathoverflow500099.lean#L3949),
  [`Mathoverflow500099.not_isNoetherianRing_mop_shiftLeavitt`](Mathoverflow500099.lean#L3981),
  [`Mathoverflow500099.no_polynomial_identity_shiftLeavitt`](Mathoverflow500099.lean#L4172),
  [`Mathoverflow500099.exists_genericModule_of_leftOreDomain`](Mathoverflow500099.lean#L4932),
  [`Mathoverflow500099.exists_genericModule_of_isNoetherian_domain`](Mathoverflow500099.lean#L5066),
  and [`Mathoverflow500099.exists_genericModule_of_commDomain`](Mathoverflow500099.lean#L5075):
  failure of left and right Noetherianity and of every nontrivial polynomial identity on
  `ShiftLeavitt P`, contrasted with existence of endolength-`1` generic modules over all
  infinite-dimensional left Ore, left Noetherian (via Goldie's theorem), and commutative domains.
- [`Mathoverflow500099.isLocallyFiniteField_iff`](Mathoverflow500099.lean#L5094),
  [`Mathoverflow500099.counterexample_truncatedLeavitt`](Mathoverflow500099.lean#L5249),
  [`Mathoverflow500099.exists_counterexample_of_not_locallyFinite`](Mathoverflow500099.lean#L5270),
  [`Mathoverflow500099.counterexample_ratFunc_zmod`](Mathoverflow500099.lean#L5299),
  [`Mathoverflow500099.counterexample_algClosure_ratFunc_zmod`](Mathoverflow500099.lean#L5317), and
  [`Mathoverflow500099.not_main`](Mathoverflow500099.lean#L5349): field-theoretic characterization,
  explicit counterexamples in characteristic zero and every prime characteristic, and the
  universe-polymorphic negative answer to MathOverflow question 500099.

## Repository Layout

- `Mathoverflow500099.lean` -- complete Lean 4 definitions and proofs (zero `sorry`, standard
  axioms `propext`, `Quot.sound`, and `Classical.choice`).
- `Challenge.lean`, `Solution.lean`, `comparator.json` -- statement specification, solution entry
  point, and Comparator configuration (`82` proof obligations covering all `50` public theorems and
  `32` supporting structure-field lemmas).
- `paper/mathoverflow_500099.tex`, `paper/mathoverflow_500099.pdf` -- `29`-page companion paper in
  AMS format.
- `formalization.yaml` -- Palomar `v0.4` metadata and declaration-level alignment.

## Build and Verification

```sh
lake exe cache get
lake build
./scripts/verify-comparator.sh
python3 scripts/check-lean-sources.py Mathoverflow500099.lean Solution.lean
ruby scripts/validate-formalization.rb formalization.yaml
```

## License

Released under the Apache License 2.0 (see `LICENSE`).

## Registry

Prepared for submission via https://submit.palomar-registry.org/.
