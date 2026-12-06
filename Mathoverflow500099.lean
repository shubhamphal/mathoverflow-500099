module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Generic Modules over Finitely Presented Algebras of Infinite Representation Type

This module resolves MathOverflow question 500099 (posed by kevkev1695, September 2025), which asks
whether every finitely presented associative unital algebra `A ≅ k⟨x₁, ..., xₙ⟩ / I` (`I` finitely
generated as a two-sided ideal) over an infinite field `k` admitting infinitely many pairwise
non-isomorphic finite-dimensional indecomposable left `A`-modules must admit a generic left
`A`-module (an indecomposable left `A`-module of infinite dimension over `k` and of finite length
over its endomorphism ring `End_A(M)`). We answer this question in the negative over every
non-locally-finite field `k` of arbitrary characteristic (that is, every field of characteristic
zero and every field of positive characteristic `p` not algebraic over `𝔽_p`), and establish a
complete structure theory for the endofinite and finite-dimensional left modules over the resulting
family of affine-shift truncated Leavitt algebras, together with the complementary positive theorem
for infinite-dimensional left Ore domains.

## Main definitions and results

* `Mathoverflow500099.ShiftParams` and `Mathoverflow500099.ShiftLeavitt`: for any field `k` and
  injective affine-shift datum `P = (α, β, σ)` (`α ∈ kˣ`, `β ∈ k`, `σ : ℤ → k` injective with
  `α · σ(n) + β = σ(n + 1)`), the `5`-generator, `12`-relation finitely presented `k`-algebra
  `A(P) = k⟨q₀, q₁, p₀, p₁, z⟩ / I(P)` combining common-domain binary partial-isometry relations
  (`p₀ q₁ = p₁ q₀ = 0`, `p₀ q₀ = p₁ q₁`, `qᵢ pᵢ qᵢ = qᵢ`, `pᵢ qᵢ pᵢ = pᵢ`) with affine height-shift
  relations (`z qᵢ = qᵢ (α z + β)`, `z pᵢ = pᵢ α⁻¹ (z - β)`, `(z - σ(0))(1 - p₀ q₀) = 0`),
  specializing to the integer-coefficient algebra `Mathoverflow500099.TruncatedLeavitt` in
  characteristic zero and `Mathoverflow500099.MultTruncatedLeavitt` for any non-torsion unit `ζ`.
* `Mathoverflow500099.treeRep_surjective`, `Mathoverflow500099.isSimpleModule_treeModule`, and
  `Mathoverflow500099.treeModule_end_algEquiv`: for every `m ≥ 1`, the complete binary-tree module
  `S_m` of depth `m` has `dim_k S_m = 2^m - 1`, surjective representation `A(P) ↠ End_k(S_m)` via
  the matrix units `q_w (1 - q₀ p₀ - q₁ p₁) p_{w'}`, simple and absolutely simple module structure
  (`End_{A(P)}(S_m) ≃ₐ[k] k`), and pairwise non-isomorphism for distinct depths.
* `Mathoverflow500099.specPoly_annihilate_of_endofinite` and
  `Mathoverflow500099.specPoly_module_linearEquiv`: every endofinite left `A(P)`-module `M` of
  endolength `L` is annihilated by `P_N(z) = ∏_{j = 0}^{N - 1} (z - σ(-j))` (`N = max L 1`) via the
  division-ring bimodule doubling bound, Schur `Hom`-space dimension control, ascending `E`-socle
  induction, and automatic Jordan-block elimination, and decomposes canonically as
  `M ≃ₗ[A(P)] ∏_{t : Fin N} (TreeNode (t + 1) → RootSpace P M t)`.
* `Mathoverflow500099.isSemisimpleModule_of_endofinite`,
  `Mathoverflow500099.indecomposable_endofinite_iff`,
  `Mathoverflow500099.not_exists_genericModule_shiftLeavitt`,
  `Mathoverflow500099.finiteDimensional_shortExact_splits`, and
  `Mathoverflow500099.not_isStronglyUnbounded_shiftLeavitt`: every endofinite (and hence every
  finite-dimensional) left `A(P)`-module is semisimple; every indecomposable endofinite left
  `A(P)`-module is isomorphic to a unique `S_m` (with sharp endolength `2^m - 1`); `A(P)` admits no
  generic module; all extensions between finite-dimensional `A(P)`-modules split; and every
  dimension admits at most one isomorphism class of finite-dimensional indecomposables.
* `Mathoverflow500099.not_isNoetherianRing_shiftLeavitt`,
  `Mathoverflow500099.not_isNoetherianRing_mop_shiftLeavitt`,
  `Mathoverflow500099.no_polynomial_identity_shiftLeavitt`, and
  `Mathoverflow500099.exists_genericModule_of_leftOreDomain`: `A(P)` is neither left nor right
  Noetherian, is infinite-dimensional, and satisfies no nontrivial polynomial identity over `k`,
  while every infinite-dimensional left Ore domain over `k` admits an endolength-`1` generic module.
* `Mathoverflow500099.isLocallyFiniteField_iff`,
  `Mathoverflow500099.exists_counterexample_of_not_locallyFinite`,
  `Mathoverflow500099.counterexample_truncatedLeavitt`,
  `Mathoverflow500099.counterexample_ratFunc_zmod`,
  `Mathoverflow500099.counterexample_algClosure_ratFunc_zmod`, and `Mathoverflow500099.not_main`:
  universal counterexamples across all characteristic-zero fields, all non-locally-finite fields,
  `𝔽_p(X)`, and `AlgebraicClosure (𝔽_p(X))` for every prime `p`, refuting the universal claim in
  every universe `u`.
-/

@[expose] public section

namespace Mathoverflow500099

open Polynomial
open scoped nonZeroDivisors

universe u v

/-! ### Section 1: Problem Predicates and Affine-Shift Truncated Leavitt Algebras -/

section ProblemPredicates

variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

/-- A finite presentation of an associative unital `k`-algebra `A` is a surjective `k`-algebra
homomorphism from a free algebra on finitely many generators whose two-sided kernel is generated by
a finite set of relations. -/
def IsFinitelyPresented (k A : Type u) [Field k] [Ring A] [Algebra k A] : Prop :=
  ∃ (n : ℕ) (f : FreeAlgebra k (Fin n) →ₐ[k] A)
    (relations : Finset (FreeAlgebra k (Fin n))),
      Function.Surjective f ∧ TwoSidedIdeal.ker f = TwoSidedIdeal.span (↑relations)

/-- A nonzero left `A`-module is indecomposable when its endomorphism ring contains no idempotent
other than `0` and `1`. -/
def IsIndecomposableModule (M : ModuleCat.{u} A) : Prop :=
  Nontrivial M ∧ ∀ e : Module.End A M, e * e = e → e = 0 ∨ e = 1

/-- Finite dimensionality over `k` after restricting scalars along `algebraMap k A`. -/
def IsFiniteDimensional (k : Type u) [Field k] [Algebra k A] (M : ModuleCat.{u} A) : Prop :=
  letI : Module k M := Module.compHom M (algebraMap k A)
  FiniteDimensional k M

/-- A left `A`-module is a generic module (in the sense of Crawley-Boevey) if it is indecomposable,
infinite-dimensional over `k`, and of finite length over its endomorphism ring. -/
def IsGenericModule (k : Type u) [Field k] [Algebra k A] (M : ModuleCat.{u} A) : Prop :=
  IsIndecomposableModule M ∧ ¬ IsFiniteDimensional k M ∧ IsFiniteLength (Module.End A M) M

/-- An algebra has infinite representation type if it admits infinitely many pairwise non-isomorphic
finite-dimensional indecomposable left modules. -/
def HasInfiniteRepresentationType (k A : Type u) [Field k] [Ring A] [Algebra k A] : Prop :=
  ∃ M : ℕ → ModuleCat.{u} A,
    (∀ i, IsFiniteDimensional k (M i) ∧ IsIndecomposableModule (M i)) ∧
    ∀ i j, i ≠ j → IsEmpty (M i ≃ₗ[A] M j)

/-- An algebra has strongly unbounded representation type if infinitely many dimensions `d : ℕ` each
support infinitely many pairwise non-isomorphic `d`-dimensional indecomposable left modules. -/
def IsStronglyUnbounded (k A : Type u) [Field k] [Ring A] [Algebra k A] : Prop :=
  Set.Infinite { d : ℕ | ∃ M : ℕ → ModuleCat.{u} A,
    (∀ i, IsFiniteDimensional k (M i) ∧ IsIndecomposableModule (M i) ∧
      @Module.finrank k (M i) _ _ (Module.compHom (M i) (algebraMap k A)) = d) ∧
    ∀ i j, i ≠ j → IsEmpty (M i ≃ₗ[A] M j) }

/-- A field `k` is locally finite (equivalently, algebraic over a finite prime field) when every
unit of `k` has finite multiplicative order. -/
def IsLocallyFiniteField (k : Type u) [Field k] : Prop :=
  ∀ ζ : kˣ, IsOfFinOrder ζ

lemma isIndecomposable_of_linearEquiv {M N : ModuleCat.{u} A} (e : M ≃ₗ[A] N)
    (hM : IsIndecomposableModule M) : IsIndecomposableModule N := by
  refine ⟨let ⟨x, y, hxy⟩ := hM.1; ⟨⟨e x, e y, e.injective.ne hxy⟩⟩, fun f hf => ?_⟩
  let g : Module.End A M := e.symm.toLinearMap.comp (f.comp e.toLinearMap)
  have hg : g * g = g := by
    ext x
    change e.symm (f (e (e.symm (f (e x))))) = e.symm (f (e x))
    rw [e.apply_symm_apply]
    exact congrArg e.symm (LinearMap.congr_fun hf (e x))
  rcases hM.2 g hg with h0 | h1
  · left
    ext y
    have hy := congrArg e (LinearMap.congr_fun h0 (e.symm y))
    simpa [g] using hy
  · right
    ext y
    have hy := congrArg e (LinearMap.congr_fun h1 (e.symm y))
    simpa [g] using hy

lemma isFiniteDimensional_iff {M : Type u} [AddCommGroup M] [Module k M] [Module A M]
    [IsScalarTower k A M] :
    IsFiniteDimensional k (ModuleCat.of A M) ↔ FiniteDimensional k M := by
  have heq : Module.compHom (ModuleCat.of A M) (algebraMap k A) = ‹Module k M› := by
    ext c x
    change algebraMap k A c • x = c • x
    exact algebraMap_smul A c x
  dsimp [IsFiniteDimensional]
  rw [heq]

lemma finrank_compHom_eq {M : Type u} [AddCommGroup M] [Module k M] [Module A M]
    [IsScalarTower k A M] :
    @Module.finrank k (ModuleCat.of A M) _ _
      (Module.compHom (ModuleCat.of A M) (algebraMap k A)) = Module.finrank k M := by
  have heq : Module.compHom (ModuleCat.of A M) (algebraMap k A) = ‹Module k M› := by
    ext c x
    exact algebraMap_smul A c x
  rw [heq]

lemma finrank_eq_of_algLinearEquiv {M N : ModuleCat.{u} A} (e : M ≃ₗ[A] N) :
    @Module.finrank k M _ _ (Module.compHom M (algebraMap k A)) =
      @Module.finrank k N _ _ (Module.compHom N (algebraMap k A)) := by
  let : Module k M := Module.compHom M (algebraMap k A)
  let : Module k N := Module.compHom N (algebraMap k A)
  let ek : M ≃ₗ[k] N :=
    { toFun := e.toFun
      invFun := e.invFun
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := e.map_add'
      map_smul' := fun c x => e.map_smul' (algebraMap k A c) x }
  exact LinearEquiv.finrank_eq ek

end ProblemPredicates

/-- Injective affine-shift parameters `(α, β, σ)` over a field `k`: `α ∈ kˣ`, `β ∈ k`, and
`σ : ℤ → k` is an injective two-sided orbit of the invertible affine map `t ↦ α t + β`. -/
structure ShiftParams (k : Type u) [Field k] where
  /-- Multiplicative slope of the affine height shift. -/
  α : kˣ
  /-- Additive translation of the affine height shift. -/
  β : k
  /-- Spectral sequence `σ : ℤ → k` indexing the height eigenspaces. -/
  σ : ℤ → k
  /-- Distinct integer heights yield distinct eigenvalues in `k`. -/
  σ_injective : Function.Injective σ
  /-- Forward affine recurrence `α · σ(n) + β = σ(n + 1)`. -/
  σ_step : ∀ n : ℤ, (α : k) * σ n + β = σ (n + 1)

namespace ShiftParams

section General

variable {k : Type u} [Field k] (P : ShiftParams k)

lemma σ_pred (n : ℤ) : ((P.α⁻¹ : kˣ) : k) * (P.σ n - P.β) = P.σ (n - 1) := by
  have h := P.σ_step (n - 1)
  rw [sub_add_cancel] at h
  have h' : P.σ n - P.β = (P.α : k) * P.σ (n - 1) := by
    rw [← h, add_sub_cancel_right]
  rw [h', ← mul_assoc, Units.inv_mul, one_mul]

lemma σ_sub_ne_zero {m n : ℤ} (h : m ≠ n) : P.σ m - P.σ n ≠ 0 :=
  sub_ne_zero.mpr fun heq => h (P.σ_injective heq)

end General

lemma additive_step (k : Type u) [Field k] (n : ℤ) :
    ((1 : kˣ) : k) * (n : k) + 1 = ((n + 1 : ℤ) : k) := by
  push_cast
  ring

/-- Canonical additive shift parameters `α = 1`, `β = 1`, `σ(n) = n` over any field of
characteristic zero, yielding integer coefficients in `{-1, 0, 1}`. -/
def additive (k : Type u) [Field k] [CharZero k] : ShiftParams k where
  α := 1
  β := 1
  σ := fun n => (n : k)
  σ_injective := Int.cast_injective
  σ_step := additive_step k

lemma zpow_injective_of_not_isOfFinOrder {k : Type u} [Field k] {ζ : kˣ}
    (hζ : ¬ IsOfFinOrder ζ) : Function.Injective (fun n : ℤ => ((ζ ^ n : kˣ) : k)) := by
  intro m n hmn
  have hu : ζ ^ m = ζ ^ n := Units.ext hmn
  by_contra hne
  have hpos : ∃ d : ℕ, 0 < d ∧ ζ ^ d = 1 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨(n - m).toNat, by omega, ?_⟩
      have hd : ((n - m).toNat : ℤ) = n - m := Int.toNat_of_nonneg (by omega)
      rw [← zpow_natCast, hd, zpow_sub, hu, mul_inv_cancel]
    · refine ⟨(m - n).toNat, by omega, ?_⟩
      have hd : ((m - n).toNat : ℤ) = m - n := Int.toNat_of_nonneg (by omega)
      rw [← zpow_natCast, hd, zpow_sub, hu, mul_inv_cancel]
  obtain ⟨d, hd, hpow⟩ := hpos
  exact hζ (isOfFinOrder_iff_pow_eq_one.mpr ⟨d, hd, hpow⟩)

lemma mul_zpow_step {k : Type u} [Field k] (ζ : kˣ) (n : ℤ) :
    (ζ : k) * ((ζ ^ n : kˣ) : k) + 0 = ((ζ ^ (n + 1) : kˣ) : k) := by
  rw [add_zero, zpow_add_one, Units.val_mul, mul_comm]

/-- Canonical multiplicative shift parameters `α = ζ`, `β = 0`, `σ(n) = ζ^n` over any field `k`
(of arbitrary characteristic) equipped with a unit `ζ ∈ kˣ` of infinite multiplicative order. -/
def multiplicative {k : Type u} [Field k] (ζ : kˣ) (hζ : ¬ IsOfFinOrder ζ) : ShiftParams k where
  α := ζ
  β := 0
  σ := fun n => ((ζ ^ n : kˣ) : k)
  σ_injective := zpow_injective_of_not_isOfFinOrder hζ
  σ_step := mul_zpow_step ζ

end ShiftParams

section ShiftLeavittDef

variable {k : Type u} [Field k]

/-- Predicate expressing that five elements `(q₀, q₁, p₀, p₁, z)` of a `k`-algebra `B` satisfy the
twelve defining relations of the affine-shift truncated Leavitt algebra for `P : ShiftParams k`. -/
structure IsShiftLeavittTuple (P : ShiftParams k) {B : Type*} [Ring B] [Algebra k B]
    (q₀ q₁ p₀ p₁ z : B) : Prop where
  /-- Left-up annihilates right-down: `p₀ q₁ = 0`. -/
  p₀_q₁ : p₀ * q₁ = 0
  /-- Right-up annihilates left-down: `p₁ q₀ = 0`. -/
  p₁_q₀ : p₁ * q₀ = 0
  /-- Common internal-node projection: `p₀ q₀ = p₁ q₁`. -/
  p₀_q₀_eq : p₀ * q₀ = p₁ * q₁
  /-- Left-down partial-isometry identity: `q₀ p₀ q₀ = q₀`. -/
  q₀_p₀_q₀ : q₀ * p₀ * q₀ = q₀
  /-- Left-up partial-isometry identity: `p₀ q₀ p₀ = p₀`. -/
  p₀_q₀_p₀ : p₀ * q₀ * p₀ = p₀
  /-- Right-down partial-isometry identity: `q₁ p₁ q₁ = q₁`. -/
  q₁_p₁_q₁ : q₁ * p₁ * q₁ = q₁
  /-- Right-up partial-isometry identity: `p₁ q₁ p₁ = p₁`. -/
  p₁_q₁_p₁ : p₁ * q₁ * p₁ = p₁
  /-- Left-down height shift: `z q₀ = q₀ (α z + β)`. -/
  z_q₀ : z * q₀ = q₀ * (algebraMap k B (P.α : k) * z + algebraMap k B P.β)
  /-- Right-down height shift: `z q₁ = q₁ (α z + β)`. -/
  z_q₁ : z * q₁ = q₁ * (algebraMap k B (P.α : k) * z + algebraMap k B P.β)
  /-- Left-up height shift: `z p₀ = p₀ α⁻¹ (z - β)`. -/
  z_p₀ : z * p₀ = p₀ * (algebraMap k B ((P.α⁻¹ : kˣ) : k) * (z - algebraMap k B P.β))
  /-- Right-up height shift: `z p₁ = p₁ α⁻¹ (z - β)`. -/
  z_p₁ : z * p₁ = p₁ * (algebraMap k B ((P.α⁻¹ : kˣ) : k) * (z - algebraMap k B P.β))
  /-- Leaf-height pinning: `(z - σ(0))(1 - p₀ q₀) = 0`. -/
  z_leaf : (z - algebraMap k B (P.σ 0)) * (1 - p₀ * q₀) = 0

/-- Indexed list of the twelve defining relations in `FreeAlgebra k (Fin 5)`, with generators
`0 ↦ q₀`, `1 ↦ q₁`, `2 ↦ p₀`, `3 ↦ p₁`, `4 ↦ z`. -/
noncomputable def shiftLeavittRel (P : ShiftParams k) : Fin 12 → FreeAlgebra k (Fin 5)
  | 0 => FreeAlgebra.ι k 2 * FreeAlgebra.ι k 1
  | 1 => FreeAlgebra.ι k 3 * FreeAlgebra.ι k 0
  | 2 => FreeAlgebra.ι k 2 * FreeAlgebra.ι k 0 - FreeAlgebra.ι k 3 * FreeAlgebra.ι k 1
  | 3 => FreeAlgebra.ι k 0 * FreeAlgebra.ι k 2 * FreeAlgebra.ι k 0 - FreeAlgebra.ι k 0
  | 4 => FreeAlgebra.ι k 2 * FreeAlgebra.ι k 0 * FreeAlgebra.ι k 2 - FreeAlgebra.ι k 2
  | 5 => FreeAlgebra.ι k 1 * FreeAlgebra.ι k 3 * FreeAlgebra.ι k 1 - FreeAlgebra.ι k 1
  | 6 => FreeAlgebra.ι k 3 * FreeAlgebra.ι k 1 * FreeAlgebra.ι k 3 - FreeAlgebra.ι k 3
  | 7 => FreeAlgebra.ι k 4 * FreeAlgebra.ι k 0 -
      FreeAlgebra.ι k 0 *
        (algebraMap k _ (P.α : k) * FreeAlgebra.ι k 4 + algebraMap k _ P.β)
  | 8 => FreeAlgebra.ι k 4 * FreeAlgebra.ι k 1 -
      FreeAlgebra.ι k 1 *
        (algebraMap k _ (P.α : k) * FreeAlgebra.ι k 4 + algebraMap k _ P.β)
  | 9 => FreeAlgebra.ι k 4 * FreeAlgebra.ι k 2 -
      FreeAlgebra.ι k 2 *
        (algebraMap k _ ((P.α⁻¹ : kˣ) : k) * (FreeAlgebra.ι k 4 - algebraMap k _ P.β))
  | 10 => FreeAlgebra.ι k 4 * FreeAlgebra.ι k 3 -
      FreeAlgebra.ι k 3 *
        (algebraMap k _ ((P.α⁻¹ : kˣ) : k) * (FreeAlgebra.ι k 4 - algebraMap k _ P.β))
  | 11 => (FreeAlgebra.ι k 4 - algebraMap k _ (P.σ 0)) *
      (1 - FreeAlgebra.ι k 2 * FreeAlgebra.ι k 0)

/-- The finite set of at most twelve defining relations in `FreeAlgebra k (Fin 5)`. -/
noncomputable def shiftLeavittRelSet (P : ShiftParams k) : Finset (FreeAlgebra k (Fin 5)) :=
  let : DecidableEq (FreeAlgebra k (Fin 5)) := Classical.decEq _
  Finset.univ.image (shiftLeavittRel P)

/-- The two-sided relation ideal in `FreeAlgebra k (Fin 5)` generated by `shiftLeavittRelSet P`. -/
noncomputable def shiftLeavittIdeal (P : ShiftParams k) : TwoSidedIdeal (FreeAlgebra k (Fin 5)) :=
  TwoSidedIdeal.span (↑(shiftLeavittRelSet P) : Set (FreeAlgebra k (Fin 5)))

/-- The `5`-generator, `12`-relation affine-shift truncated Leavitt `k`-algebra
`A(P) = FreeAlgebra k (Fin 5) / shiftLeavittIdeal P`. -/
abbrev ShiftLeavitt (P : ShiftParams k) : Type u :=
  (shiftLeavittIdeal P).ringCon.Quotient

/-- The `5`-generator, `12`-relation integer-coefficient height-graded truncated Leavitt `k`-algebra
`A_k` over any field `k` of characteristic zero. -/
abbrev TruncatedLeavitt (k : Type u) [Field k] [CharZero k] : Type u :=
  ShiftLeavitt (ShiftParams.additive k)

/-- The `5`-generator, `12`-relation multiplicative truncated Leavitt `k`-algebra `A_{k, ζ}` over
any field `k` (of arbitrary characteristic) with a non-torsion unit `ζ ∈ kˣ`. -/
abbrev MultTruncatedLeavitt {k : Type u} [Field k] (ζ : kˣ) (hζ : ¬ IsOfFinOrder ζ) : Type u :=
  ShiftLeavitt (ShiftParams.multiplicative ζ hζ)

end ShiftLeavittDef

namespace ShiftLeavitt

variable {k : Type u} [Field k] (P : ShiftParams k)

/-- The canonical surjective `k`-algebra projection `FreeAlgebra k (Fin 5) →ₐ[k] ShiftLeavitt P`. -/
noncomputable def mkAlgHom : FreeAlgebra k (Fin 5) →ₐ[k] ShiftLeavitt P where
  toRingHom := (shiftLeavittIdeal P).ringCon.mk'
  commutes' _ := rfl

lemma mkAlgHom_surjective : Function.Surjective (mkAlgHom P) :=
  Quotient.mk''_surjective

lemma ker_mkAlgHom : TwoSidedIdeal.ker (mkAlgHom P) = shiftLeavittIdeal P :=
  TwoSidedIdeal.ker_ringCon_mk' (shiftLeavittIdeal P)

lemma card_shiftLeavittRelSet_le : (shiftLeavittRelSet P).card ≤ 12 := by
  classical
  simpa [shiftLeavittRelSet] using Finset.card_image_le (s := (Finset.univ : Finset (Fin 12)))
    (f := shiftLeavittRel P)

/-- Every affine-shift truncated Leavitt algebra `ShiftLeavitt P` is finitely presented over `k`
(with `5` generators and at most `12` quadratic/cubic defining relations). -/
theorem isFinitelyPresented : IsFinitelyPresented k (ShiftLeavitt P) :=
  ⟨5, mkAlgHom P, shiftLeavittRelSet P, mkAlgHom_surjective P, ker_mkAlgHom P⟩

/-- Generator `q₀` (left-child downward shift). -/
noncomputable def q₀ : ShiftLeavitt P := mkAlgHom P (FreeAlgebra.ι k 0)

/-- Generator `q₁` (right-child downward shift). -/
noncomputable def q₁ : ShiftLeavitt P := mkAlgHom P (FreeAlgebra.ι k 1)

/-- Generator `p₀` (left-child upward shift). -/
noncomputable def p₀ : ShiftLeavitt P := mkAlgHom P (FreeAlgebra.ι k 2)

/-- Generator `p₁` (right-child upward shift). -/
noncomputable def p₁ : ShiftLeavitt P := mkAlgHom P (FreeAlgebra.ι k 3)

/-- Generator `z` (height grading operator). -/
noncomputable def z : ShiftLeavitt P := mkAlgHom P (FreeAlgebra.ι k 4)

/-- Branch-indexed downward generator: `false ↦ q₀`, `true ↦ q₁`. -/
noncomputable def qGen : Bool → ShiftLeavitt P
  | false => q₀ P
  | true => q₁ P

/-- Branch-indexed upward generator: `false ↦ p₀`, `true ↦ p₁`. -/
noncomputable def pGen : Bool → ShiftLeavitt P
  | false => p₀ P
  | true => p₁ P

/-- Common internal-node idempotent `π = p₀ q₀ = p₁ q₁`. -/
noncomputable def internalIdem : ShiftLeavitt P := p₀ P * q₀ P

/-- Leaf-projection idempotent `ℓ = 1 - p₀ q₀`. -/
noncomputable def leafIdem : ShiftLeavitt P := 1 - p₀ P * q₀ P

/-- Root-projection idempotent `e = 1 - q₀ p₀ - q₁ p₁`. -/
noncomputable def rootIdem : ShiftLeavitt P := 1 - q₀ P * p₀ P - q₁ P * p₁ P

/-- Downward path monomial along a binary word `w : List Bool`. -/
noncomputable def qWord : List Bool → ShiftLeavitt P
  | [] => 1
  | b :: w => qGen P b * qWord w

/-- Upward path monomial along a binary word `w : List Bool` (in reverse order). -/
noncomputable def pWord : List Bool → ShiftLeavitt P
  | [] => 1
  | b :: w => pWord w * pGen P b

/-- The spectral polynomial `P_N(X) = ∏_{j = 0}^{N - 1} (X - σ(-j)) ∈ k[X]`. -/
noncomputable def specPolynomial (N : ℕ) : k[X] :=
  ∏ j ∈ Finset.range N, (Polynomial.X - Polynomial.C (P.σ (-(j : ℤ))))

/-- Evaluation `P_N(z) = ∏_{j = 0}^{N - 1} (z - σ(-j)) ∈ ShiftLeavitt P`. -/
noncomputable def specPoly (N : ℕ) : ShiftLeavitt P :=
  Polynomial.aeval (z P) (specPolynomial P N)

private lemma mkAlgHom_rel_eq_zero (i : Fin 12) : mkAlgHom P (shiftLeavittRel P i) = 0 := by
  change shiftLeavittRel P i ∈ TwoSidedIdeal.ker (mkAlgHom P)
  rw [ker_mkAlgHom]
  apply TwoSidedIdeal.subset_span
  classical
  change shiftLeavittRel P i ∈
    (Finset.image (shiftLeavittRel P) Finset.univ : Set (FreeAlgebra k (Fin 5)))
  exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))

/-- The five canonical generators of `ShiftLeavitt P` satisfy all twelve defining relations. -/
theorem isTuple_generators : IsShiftLeavittTuple P (q₀ P) (q₁ P) (p₀ P) (p₁ P) (z P) where
  p₀_q₁ := by simpa [shiftLeavittRel, p₀, q₁, map_mul] using mkAlgHom_rel_eq_zero P 0
  p₁_q₀ := by simpa [shiftLeavittRel, p₁, q₀, map_mul] using mkAlgHom_rel_eq_zero P 1
  p₀_q₀_eq := sub_eq_zero.mp (by
    simpa [shiftLeavittRel, p₀, q₀, p₁, q₁, map_sub, map_mul] using mkAlgHom_rel_eq_zero P 2)
  q₀_p₀_q₀ := sub_eq_zero.mp (by
    simpa [shiftLeavittRel, q₀, p₀, map_sub, map_mul] using mkAlgHom_rel_eq_zero P 3)
  p₀_q₀_p₀ := sub_eq_zero.mp (by
    simpa [shiftLeavittRel, q₀, p₀, map_sub, map_mul] using mkAlgHom_rel_eq_zero P 4)
  q₁_p₁_q₁ := sub_eq_zero.mp (by
    simpa [shiftLeavittRel, q₁, p₁, map_sub, map_mul] using mkAlgHom_rel_eq_zero P 5)
  p₁_q₁_p₁ := sub_eq_zero.mp (by
    simpa [shiftLeavittRel, q₁, p₁, map_sub, map_mul] using mkAlgHom_rel_eq_zero P 6)
  z_q₀ := sub_eq_zero.mp (by
    simpa [shiftLeavittRel, z, q₀, map_sub, map_mul, map_add] using mkAlgHom_rel_eq_zero P 7)
  z_q₁ := sub_eq_zero.mp (by
    simpa [shiftLeavittRel, z, q₁, map_sub, map_mul, map_add] using mkAlgHom_rel_eq_zero P 8)
  z_p₀ := sub_eq_zero.mp (by
    simpa [shiftLeavittRel, z, p₀, map_sub, map_mul] using mkAlgHom_rel_eq_zero P 9)
  z_p₁ := sub_eq_zero.mp (by
    simpa [shiftLeavittRel, z, p₁, map_sub, map_mul] using mkAlgHom_rel_eq_zero P 10)
  z_leaf := by
    simpa [shiftLeavittRel, z, p₀, q₀, map_sub, map_mul, map_one] using mkAlgHom_rel_eq_zero P 11

noncomputable def tupleFn {B : Type*} (bq₀ bq₁ bp₀ bp₁ bz : B) : Fin 5 → B
  | 0 => bq₀
  | 1 => bq₁
  | 2 => bp₀
  | 3 => bp₁
  | 4 => bz

lemma freeLift_respects_ringCon {P : ShiftParams k} {B : Type*} [Ring B] [Algebra k B]
    {bq₀ bq₁ bp₀ bp₁ bz : B} (h : IsShiftLeavittTuple P bq₀ bq₁ bp₀ bp₁ bz)
    (x y : FreeAlgebra k (Fin 5)) (hxy : (shiftLeavittIdeal P).ringCon x y) :
    FreeAlgebra.lift k (tupleFn bq₀ bq₁ bp₀ bp₁ bz) x =
      FreeAlgebra.lift k (tupleFn bq₀ bq₁ bp₀ bp₁ bz) y := by
  let φ : FreeAlgebra k (Fin 5) →ₐ[k] B := FreeAlgebra.lift k (tupleFn bq₀ bq₁ bp₀ bp₁ bz)
  have hmem : x - y ∈ shiftLeavittIdeal P := ((shiftLeavittIdeal P).rel_iff x y).mp hxy
  have hsub : x - y ∈ TwoSidedIdeal.ker φ := by
    refine TwoSidedIdeal.span_le.mpr ?_ hmem
    intro r hr
    classical
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hr)
    apply (TwoSidedIdeal.mem_ker φ).mpr
    fin_cases i
    · simp [φ, shiftLeavittRel, tupleFn, h.p₀_q₁]
    · simp [φ, shiftLeavittRel, tupleFn, h.p₁_q₀]
    · simp [φ, shiftLeavittRel, tupleFn, h.p₀_q₀_eq]
    · simp [φ, shiftLeavittRel, tupleFn, h.q₀_p₀_q₀]
    · simp [φ, shiftLeavittRel, tupleFn, h.p₀_q₀_p₀]
    · simp [φ, shiftLeavittRel, tupleFn, h.q₁_p₁_q₁]
    · simp [φ, shiftLeavittRel, tupleFn, h.p₁_q₁_p₁]
    · simp [φ, shiftLeavittRel, tupleFn, h.z_q₀]
    · simp [φ, shiftLeavittRel, tupleFn, h.z_q₁]
    · simp [φ, shiftLeavittRel, tupleFn, h.z_p₀]
    · simp [φ, shiftLeavittRel, tupleFn, h.z_p₁]
    · simp [φ, shiftLeavittRel, tupleFn, h.z_leaf]
  have h0 : φ (x - y) = 0 := (TwoSidedIdeal.mem_ker φ).mp hsub
  exact sub_eq_zero.mp (by rwa [map_sub] at h0)

lemma lift_map_mul {P : ShiftParams k} {B : Type*} [Ring B] [Algebra k B]
    {bq₀ bq₁ bp₀ bp₁ bz : B} (h : IsShiftLeavittTuple P bq₀ bq₁ bp₀ bp₁ bz)
    (a b : ShiftLeavitt P) :
    Quotient.lift (FreeAlgebra.lift k (tupleFn bq₀ bq₁ bp₀ bp₁ bz))
        (freeLift_respects_ringCon h) (a * b) =
      Quotient.lift (FreeAlgebra.lift k (tupleFn bq₀ bq₁ bp₀ bp₁ bz))
        (freeLift_respects_ringCon h) a *
      Quotient.lift (FreeAlgebra.lift k (tupleFn bq₀ bq₁ bp₀ bp₁ bz))
        (freeLift_respects_ringCon h) b :=
  Quotient.inductionOn₂' a b fun x y => map_mul _ x y

lemma lift_map_add {P : ShiftParams k} {B : Type*} [Ring B] [Algebra k B]
    {bq₀ bq₁ bp₀ bp₁ bz : B} (h : IsShiftLeavittTuple P bq₀ bq₁ bp₀ bp₁ bz)
    (a b : ShiftLeavitt P) :
    Quotient.lift (FreeAlgebra.lift k (tupleFn bq₀ bq₁ bp₀ bp₁ bz))
        (freeLift_respects_ringCon h) (a + b) =
      Quotient.lift (FreeAlgebra.lift k (tupleFn bq₀ bq₁ bp₀ bp₁ bz))
        (freeLift_respects_ringCon h) a +
      Quotient.lift (FreeAlgebra.lift k (tupleFn bq₀ bq₁ bp₀ bp₁ bz))
        (freeLift_respects_ringCon h) b :=
  Quotient.inductionOn₂' a b fun x y => map_add _ x y

/-- Universal property of `ShiftLeavitt P`: any tuple `(bq₀, bq₁, bp₀, bp₁, bz)` in a `k`-algebra
`B` satisfying the twelve relations induces a canonical morphism `ShiftLeavitt P →ₐ[k] B`. -/
noncomputable def liftAlgHom {P : ShiftParams k} {B : Type*} [Ring B] [Algebra k B]
    {bq₀ bq₁ bp₀ bp₁ bz : B} (h : IsShiftLeavittTuple P bq₀ bq₁ bp₀ bp₁ bz) :
    ShiftLeavitt P →ₐ[k] B where
  toFun := Quotient.lift (FreeAlgebra.lift k (tupleFn bq₀ bq₁ bp₀ bp₁ bz))
    (freeLift_respects_ringCon h)
  map_one' := map_one (FreeAlgebra.lift k (tupleFn bq₀ bq₁ bp₀ bp₁ bz))
  map_mul' := lift_map_mul h
  map_zero' := map_zero (FreeAlgebra.lift k (tupleFn bq₀ bq₁ bp₀ bp₁ bz))
  map_add' := lift_map_add h
  commutes' := fun c => AlgHom.commutes (FreeAlgebra.lift k (tupleFn bq₀ bq₁ bp₀ bp₁ bz)) c

@[simp]
lemma liftAlgHom_q₀ {P : ShiftParams k} {B : Type*} [Ring B] [Algebra k B]
    {bq₀ bq₁ bp₀ bp₁ bz : B} (h : IsShiftLeavittTuple P bq₀ bq₁ bp₀ bp₁ bz) :
    liftAlgHom h (q₀ P) = bq₀ :=
  FreeAlgebra.lift_ι_apply (tupleFn bq₀ bq₁ bp₀ bp₁ bz) 0

@[simp]
lemma liftAlgHom_q₁ {P : ShiftParams k} {B : Type*} [Ring B] [Algebra k B]
    {bq₀ bq₁ bp₀ bp₁ bz : B} (h : IsShiftLeavittTuple P bq₀ bq₁ bp₀ bp₁ bz) :
    liftAlgHom h (q₁ P) = bq₁ :=
  FreeAlgebra.lift_ι_apply (tupleFn bq₀ bq₁ bp₀ bp₁ bz) 1

@[simp]
lemma liftAlgHom_p₀ {P : ShiftParams k} {B : Type*} [Ring B] [Algebra k B]
    {bq₀ bq₁ bp₀ bp₁ bz : B} (h : IsShiftLeavittTuple P bq₀ bq₁ bp₀ bp₁ bz) :
    liftAlgHom h (p₀ P) = bp₀ :=
  FreeAlgebra.lift_ι_apply (tupleFn bq₀ bq₁ bp₀ bp₁ bz) 2

@[simp]
lemma liftAlgHom_p₁ {P : ShiftParams k} {B : Type*} [Ring B] [Algebra k B]
    {bq₀ bq₁ bp₀ bp₁ bz : B} (h : IsShiftLeavittTuple P bq₀ bq₁ bp₀ bp₁ bz) :
    liftAlgHom h (p₁ P) = bp₁ :=
  FreeAlgebra.lift_ι_apply (tupleFn bq₀ bq₁ bp₀ bp₁ bz) 3

@[simp]
lemma liftAlgHom_z {P : ShiftParams k} {B : Type*} [Ring B] [Algebra k B]
    {bq₀ bq₁ bp₀ bp₁ bz : B} (h : IsShiftLeavittTuple P bq₀ bq₁ bp₀ bp₁ bz) :
    liftAlgHom h (z P) = bz :=
  FreeAlgebra.lift_ι_apply (tupleFn bq₀ bq₁ bp₀ bp₁ bz) 4

/-- Induction principle for elements of `ShiftLeavitt P` from scalars and the five generators. -/
theorem induction_on {P : ShiftParams k} {motive : ShiftLeavitt P → Prop}
    (scalar : ∀ c : k, motive (algebraMap k (ShiftLeavitt P) c))
    (hq₀ : motive (q₀ P)) (hq₁ : motive (q₁ P))
    (hp₀ : motive (p₀ P)) (hp₁ : motive (p₁ P)) (hz : motive (z P))
    (mul : ∀ a b, motive a → motive b → motive (a * b))
    (add : ∀ a b, motive a → motive b → motive (a + b))
    (a : ShiftLeavitt P) : motive a := by
  obtain ⟨x, rfl⟩ := mkAlgHom_surjective P a
  induction x using FreeAlgebra.induction with
  | grade0 c => simpa using scalar c
  | grade1 i =>
    fin_cases i
    · exact hq₀
    · exact hq₁
    · exact hp₀
    · exact hp₁
    · exact hz
  | mul x y hx hy => rw [map_mul]; exact mul _ _ hx hy
  | add x y hx hy => rw [map_add]; exact add _ _ hx hy

/-- A subset of a left `ShiftLeavitt P`-module closed under `0`, `+`, `k`-scalars, and the actions
of `q₀, q₁, p₀, p₁, z` is closed under the action of all of `ShiftLeavitt P`. -/
lemma smul_mem_of_generators {P : ShiftParams k} {M : Type*} [AddCommGroup M]
    [Module (ShiftLeavitt P) M] {S : Set M}
    (_h0 : (0 : M) ∈ S) (hadd : ∀ {x y}, x ∈ S → y ∈ S → x + y ∈ S)
    (hscalar : ∀ (c : k) {x}, x ∈ S → algebraMap k (ShiftLeavitt P) c • x ∈ S)
    (hq₀ : ∀ {x}, x ∈ S → q₀ P • x ∈ S) (hq₁ : ∀ {x}, x ∈ S → q₁ P • x ∈ S)
    (hp₀ : ∀ {x}, x ∈ S → p₀ P • x ∈ S) (hp₁ : ∀ {x}, x ∈ S → p₁ P • x ∈ S)
    (hz : ∀ {x}, x ∈ S → z P • x ∈ S)
    (a : ShiftLeavitt P) {x : M} (hx : x ∈ S) : a • x ∈ S := by
  exact induction_on (motive := fun b => ∀ {y}, y ∈ S → b • y ∈ S)
    (fun c _ hy => hscalar c hy) (fun hy => hq₀ hy) (fun hy => hq₁ hy)
    (fun hy => hp₀ hy) (fun hy => hp₁ hy) (fun hy => hz hy)
    (fun b₁ b₂ hb₁ hb₂ _ hy => by rw [mul_smul]; exact hb₁ (hb₂ hy))
    (fun b₁ b₂ hb₁ hb₂ _ hy => by rw [add_smul]; exact hadd (hb₁ hy) (hb₂ hy)) a hx

/-! #### Basic identities in `ShiftLeavitt P` -/

lemma pGen_mul_qGen (b₁ b₂ : Bool) :
    pGen P b₁ * qGen P b₂ = if b₁ = b₂ then internalIdem P else 0 := by
  have h := isTuple_generators P
  cases b₁ <;> cases b₂ <;>
    simp [pGen, qGen, internalIdem, h.p₀_q₁, h.p₁_q₀, h.p₀_q₀_eq]

lemma qGen_pGen_qGen (b : Bool) : qGen P b * pGen P b * qGen P b = qGen P b := by
  have h := isTuple_generators P
  cases b <;> simp [qGen, pGen, h.q₀_p₀_q₀, h.q₁_p₁_q₁]

lemma pGen_qGen_pGen (b : Bool) : pGen P b * qGen P b * pGen P b = pGen P b := by
  have h := isTuple_generators P
  cases b <;> simp [qGen, pGen, h.p₀_q₀_p₀, h.p₁_q₁_p₁]

lemma pGen_mul_rootIdem (b : Bool) : pGen P b * rootIdem P = 0 := by
  have h := isTuple_generators P
  cases b
  · calc p₀ P * (1 - q₀ P * p₀ P - q₁ P * p₁ P)
        = p₀ P - p₀ P * q₀ P * p₀ P - (p₀ P * q₁ P) * p₁ P := by
          simp only [mul_sub, mul_one, mul_assoc]
      _ = 0 := by rw [h.p₀_q₀_p₀, h.p₀_q₁, sub_self, zero_mul, sub_zero]
  · calc p₁ P * (1 - q₀ P * p₀ P - q₁ P * p₁ P)
        = p₁ P - (p₁ P * q₀ P) * p₀ P - p₁ P * q₁ P * p₁ P := by
          simp only [mul_sub, mul_one, mul_assoc]
      _ = 0 := by rw [h.p₁_q₀, h.p₁_q₁_p₁, zero_mul, sub_zero, sub_self]

lemma rootIdem_mul_qGen (b : Bool) : rootIdem P * qGen P b = 0 := by
  have h := isTuple_generators P
  cases b
  · calc (1 - q₀ P * p₀ P - q₁ P * p₁ P) * q₀ P
        = q₀ P - q₀ P * p₀ P * q₀ P - q₁ P * (p₁ P * q₀ P) := by
          simp only [sub_mul, one_mul, mul_assoc]
      _ = 0 := by rw [h.q₀_p₀_q₀, h.p₁_q₀, sub_self, mul_zero, sub_zero]
  · calc (1 - q₀ P * p₀ P - q₁ P * p₁ P) * q₁ P
        = q₁ P - q₀ P * (p₀ P * q₁ P) - q₁ P * p₁ P * q₁ P := by
          simp only [sub_mul, one_mul, mul_assoc]
      _ = 0 := by rw [h.p₀_q₁, h.q₁_p₁_q₁, mul_zero, sub_zero, sub_self]

lemma rootIdem_mul_rootIdem : rootIdem P * rootIdem P = rootIdem P := by
  calc rootIdem P * (1 - q₀ P * p₀ P - q₁ P * p₁ P)
      = rootIdem P - (rootIdem P * q₀ P) * p₀ P - (rootIdem P * q₁ P) * p₁ P := by
          simp only [mul_sub, mul_one, mul_assoc]
    _ = rootIdem P := by
      have h₀ := rootIdem_mul_qGen P false
      have h₁ := rootIdem_mul_qGen P true
      simp only [qGen] at h₀ h₁
      rw [h₀, h₁, zero_mul, zero_mul, sub_zero, sub_zero]

lemma z_mul_qGen (b : Bool) :
    z P * qGen P b =
      qGen P b * (algebraMap k _ (P.α : k) * z P + algebraMap k _ P.β) := by
  have h := isTuple_generators P
  cases b
  · exact h.z_q₀
  · exact h.z_q₁

lemma z_mul_pGen (b : Bool) :
    z P * pGen P b =
      pGen P b * (algebraMap k _ ((P.α⁻¹ : kˣ) : k) * (z P - algebraMap k _ P.β)) := by
  have h := isTuple_generators P
  cases b
  · exact h.z_p₀
  · exact h.z_p₁

lemma z_sub_mul_qGen (n : ℤ) (b : Bool) :
    (z P - algebraMap k _ (P.σ (n + 1))) * qGen P b =
      algebraMap k _ (P.α : k) * (qGen P b * (z P - algebraMap k _ (P.σ n))) := by
  have hstep : algebraMap k (ShiftLeavitt P) (P.σ (n + 1)) =
      algebraMap k _ (P.α : k) * algebraMap k _ (P.σ n) + algebraMap k _ P.β := by
    rw [← P.σ_step n, map_add, map_mul]
  rw [sub_mul, z_mul_qGen, hstep]
  have hc₁ := Algebra.commutes (P.α : k) (qGen P b)
  have hc₂ := Algebra.commutes (P.σ n) (qGen P b)
  have hc₃ := Algebra.commutes P.β (qGen P b)
  simp only [mul_add, add_mul, mul_sub]
  rw [← mul_assoc (qGen P b), ← hc₁, mul_assoc (algebraMap k _ (P.α : k)) _ (qGen P b), hc₂, hc₃]
  simp only [mul_assoc]
  abel

lemma z_sub_pow_mul_qGen (n : ℤ) (b : Bool) (R : ℕ) :
    (z P - algebraMap k _ (P.σ (n + 1))) ^ R * qGen P b =
      algebraMap k _ ((P.α : k) ^ R) * (qGen P b * (z P - algebraMap k _ (P.σ n)) ^ R) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc _ (algebraMap k _ _),
      ← Algebra.commutes ((P.α : k) ^ R), mul_assoc (algebraMap k _ _),
      ← mul_assoc (z P - _), z_sub_mul_qGen]
    simp only [mul_assoc, ← pow_succ']
    rw [← mul_assoc (algebraMap k _ ((P.α : k) ^ R)), ← map_mul, ← pow_succ]

lemma z_sub_mul_pGen (n : ℤ) (b : Bool) :
    (z P - algebraMap k _ (P.σ (n - 1))) * pGen P b =
      algebraMap k _ ((P.α⁻¹ : kˣ) : k) * (pGen P b * (z P - algebraMap k _ (P.σ n))) := by
  have hpred : algebraMap k (ShiftLeavitt P) (P.σ (n - 1)) =
      algebraMap k _ ((P.α⁻¹ : kˣ) : k) *
        (algebraMap k _ (P.σ n) - algebraMap k _ P.β) := by
    rw [← P.σ_pred n, map_mul, map_sub]
  rw [sub_mul, z_mul_pGen, hpred]
  have hc₁ := Algebra.commutes ((P.α⁻¹ : kˣ) : k) (pGen P b)
  have hc₂ := Algebra.commutes (P.σ n) (pGen P b)
  have hc₃ := Algebra.commutes P.β (pGen P b)
  rw [← mul_assoc (pGen P b), ← hc₁,
    mul_assoc (algebraMap k _ ((P.α⁻¹ : kˣ) : k)) _ (pGen P b),
    sub_mul, hc₂, hc₃]
  simp only [mul_sub, mul_assoc]
  abel

lemma z_sub_pow_mul_pGen (n : ℤ) (b : Bool) (R : ℕ) :
    (z P - algebraMap k _ (P.σ (n - 1))) ^ R * pGen P b =
      algebraMap k _ (((P.α⁻¹ : kˣ) : k) ^ R) *
        (pGen P b * (z P - algebraMap k _ (P.σ n)) ^ R) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc _ (algebraMap k _ _),
      ← Algebra.commutes (((P.α⁻¹ : kˣ) : k) ^ R), mul_assoc (algebraMap k _ _),
      ← mul_assoc (z P - _), z_sub_mul_pGen]
    simp only [mul_assoc, ← pow_succ']
    rw [← mul_assoc (algebraMap k _ (((P.α⁻¹ : kˣ) : k) ^ R)), ← map_mul, ← pow_succ]

lemma z_comm_pGen_qGen (b : Bool) :
    z P * (pGen P b * qGen P b) = pGen P b * qGen P b * z P := by
  have hinv : algebraMap k (ShiftLeavitt P) ((P.α⁻¹ : kˣ) : k) *
      algebraMap k _ (P.α : k) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  rw [← mul_assoc, z_mul_pGen, mul_assoc (pGen P b), mul_assoc (algebraMap k _ _), sub_mul,
    z_mul_qGen, Algebra.commutes P.β (qGen P b)]
  calc pGen P b * (algebraMap k _ ((P.α⁻¹ : kˣ) : k) *
        (qGen P b * (algebraMap k _ (P.α : k) * z P + algebraMap k _ P.β) -
          qGen P b * algebraMap k _ P.β))
      = pGen P b * (algebraMap k _ ((P.α⁻¹ : kˣ) : k) *
          (qGen P b * (algebraMap k _ (P.α : k) * z P))) := by
          rw [mul_add, add_sub_cancel_right]
    _ = pGen P b * (qGen P b * ((algebraMap k _ ((P.α⁻¹ : kˣ) : k) *
          algebraMap k _ (P.α : k)) * z P)) := by
        rw [← mul_assoc (algebraMap k _ ((P.α⁻¹ : kˣ) : k)),
          Algebra.commutes ((P.α⁻¹ : kˣ) : k) (qGen P b)]
        simp only [mul_assoc]
    _ = pGen P b * qGen P b * z P := by rw [hinv, one_mul, mul_assoc]

lemma z_comm_qGen_pGen (b : Bool) :
    z P * (qGen P b * pGen P b) = qGen P b * pGen P b * z P := by
  have hinv : algebraMap k (ShiftLeavitt P) (P.α : k) *
      algebraMap k _ ((P.α⁻¹ : kˣ) : k) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  rw [← mul_assoc, z_mul_qGen, mul_assoc (qGen P b), add_mul, mul_assoc (algebraMap k _ _),
    z_mul_pGen, ← mul_assoc (algebraMap k _ (P.α : k)),
    Algebra.commutes (P.α : k) (pGen P b), Algebra.commutes P.β (pGen P b),
    mul_assoc (pGen P b), ← mul_assoc (algebraMap k _ (P.α : k)), hinv, one_mul,
    mul_sub, sub_add_cancel, mul_assoc]

lemma z_comm_leafIdem : z P * leafIdem P = leafIdem P * z P := by
  have hc := z_comm_pGen_qGen P false
  simp only [pGen, qGen] at hc
  dsimp [leafIdem]
  rw [mul_sub, sub_mul, mul_one, one_mul, hc]

lemma z_comm_rootIdem : z P * rootIdem P = rootIdem P * z P := by
  have h₀ := z_comm_qGen_pGen P false
  have h₁ := z_comm_qGen_pGen P true
  simp only [qGen, pGen] at h₀ h₁
  dsimp [rootIdem]
  rw [mul_sub, mul_sub, sub_mul, sub_mul, mul_one, one_mul, h₀, h₁]

lemma z_sub_σ0_mul_leafIdem :
    (z P - algebraMap k _ (P.σ 0)) * leafIdem P = 0 :=
  (isTuple_generators P).z_leaf

lemma leafIdem_mul_z_sub_σ0 :
    leafIdem P * (z P - algebraMap k _ (P.σ 0)) = 0 := by
  rw [mul_sub, ← z_comm_leafIdem, ← Algebra.commutes (P.σ 0) (leafIdem P), ← sub_mul]
  exact z_sub_σ0_mul_leafIdem P

lemma specPolynomial_dvd_of_le {m n : ℕ} (h : m ≤ n) :
    specPolynomial P m ∣ specPolynomial P n :=
  Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_mono h)

lemma specPoly_pow_smul_eq_zero_of_le {M : Type*} [AddCommGroup M] [Module (ShiftLeavitt P) M]
    {m n r s : ℕ} (hmn : m ≤ n) (hrs : r ≤ s) {x : M} (hx : specPoly P m ^ r • x = 0) :
    specPoly P n ^ s • x = 0 := by
  obtain ⟨q, hq⟩ := specPolynomial_dvd_of_le P hmn
  have hpow : specPolynomial P n ^ s =
      (specPolynomial P n ^ (s - r) * q ^ r) * specPolynomial P m ^ r := by
    calc specPolynomial P n ^ s
        = specPolynomial P n ^ (s - r) * specPolynomial P n ^ r := by
          rw [← pow_add, Nat.sub_add_cancel hrs]
      _ = specPolynomial P n ^ (s - r) * (specPolynomial P m ^ r * q ^ r) := by
          have hr : specPolynomial P n ^ r = specPolynomial P m ^ r * q ^ r := by
            rw [hq, mul_pow]
          rw [hr]
      _ = (specPolynomial P n ^ (s - r) * q ^ r) * specPolynomial P m ^ r := by
          rw [← mul_assoc, mul_right_comm]
  have hev : specPoly P n ^ s =
      Polynomial.aeval (z P) (specPolynomial P n ^ (s - r) * q ^ r) * specPoly P m ^ r := by
    dsimp [specPoly]
    rw [← map_pow, hpow, map_mul, map_pow]
  rw [hev, mul_smul, hx, smul_zero]

end ShiftLeavitt

/-! ### Section 2: The Complete Binary-Tree Tower of Absolutely Simple Modules -/

section TreeModules

/-- Vertices of the complete binary tree of depth `m`: binary words of length strictly below `m`. -/
def TreeNode (m : ℕ) : Type :=
  { w : List Bool // w.length < m }

def listOfFinFn : ∀ d : ℕ, (Fin d → Bool) → List Bool
  | 0, _ => []
  | d + 1, f => f 0 :: listOfFinFn d (fun i => f i.succ)

lemma length_listOfFinFn (d : ℕ) (f : Fin d → Bool) :
    (listOfFinFn d f).length = d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [listOfFinFn, ih]

def finFnOfList : ∀ w : List Bool, Fin w.length → Bool
  | [], i => Fin.elim0 i
  | b :: w, i => Fin.cases b (finFnOfList w) i

lemma listOfFinFn_finFnOfList (w : List Bool) :
    listOfFinFn w.length (finFnOfList w) = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [List.length_cons, listOfFinFn, finFnOfList, Fin.cases_zero, Fin.cases_succ]
    exact congrArg (b :: ·) ih

lemma finFnOfList_listOfFinFn (d : ℕ) (f : Fin d → Bool) (i : Fin d) :
    finFnOfList (listOfFinFn d f) (i.cast (length_listOfFinFn d f).symm) = f i := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j
      exact ih (fun t => f t.succ) j

lemma treeNodeEquivSigma_right_inv (m : ℕ) (s : Σ d : Fin m, (Fin d.1 → Bool)) :
    (⟨⟨(listOfFinFn s.1.1 s.2).length, (length_listOfFinFn s.1.1 s.2).trans_lt s.1.2⟩,
      finFnOfList (listOfFinFn s.1.1 s.2)⟩ : Σ d : Fin m, (Fin d.1 → Bool)) = s := by
  rcases s with ⟨⟨d, hd⟩, f⟩
  have haux : ∀ (w : List Bool) (hw : w.length = d),
      (∀ i : Fin d, finFnOfList w (i.cast hw.symm) = f i) →
      (⟨⟨w.length, hw.trans_lt hd⟩, finFnOfList w⟩ : Σ d : Fin m, (Fin d.1 → Bool)) =
        ⟨⟨d, hd⟩, f⟩ := by
    rintro w rfl hg
    exact Sigma.ext rfl (heq_of_eq (funext hg))
  exact haux (listOfFinFn d f) (length_listOfFinFn d f) (finFnOfList_listOfFinFn d f)

def treeNodeEquivSigma (m : ℕ) : TreeNode m ≃ Σ d : Fin m, (Fin d.1 → Bool) where
  toFun u := ⟨⟨u.1.length, u.2⟩, finFnOfList u.1⟩
  invFun s := ⟨listOfFinFn s.1.1 s.2, (length_listOfFinFn s.1.1 s.2).trans_lt s.1.2⟩
  left_inv u := Subtype.ext (listOfFinFn_finFnOfList u.1)
  right_inv := treeNodeEquivSigma_right_inv m

instance instDecidableEqTreeNode (m : ℕ) : DecidableEq (TreeNode m) :=
  inferInstanceAs (DecidableEq { w : List Bool // w.length < m })

instance instFintypeTreeNode (m : ℕ) : Fintype (TreeNode m) :=
  Fintype.ofEquiv (Σ d : Fin m, (Fin d.1 → Bool)) (treeNodeEquivSigma m).symm

/-- The complete binary tree of depth `m` has exactly `2^m - 1` vertices. -/
theorem card_treeNode (m : ℕ) : Fintype.card (TreeNode m) = 2 ^ m - 1 := by
  rw [Fintype.card_congr (treeNodeEquivSigma m)]
  simp only [Fintype.card_sigma, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [pow_succ]
    omega

lemma nonempty_treeNode {m : ℕ} (hm : 1 ≤ m) : Nonempty (TreeNode m) :=
  ⟨⟨[], hm⟩⟩

/-- Underlying `k`-vector space `k^(2^m - 1)` of the depth-`m` binary-tree module `S_m`. -/
abbrev TreeSpace (k : Type u) (m : ℕ) : Type u :=
  TreeNode m → k

lemma finrank_treeSpace (k : Type u) [Field k] (m : ℕ) :
    Module.finrank k (TreeSpace k m) = 2 ^ m - 1 := by
  rw [Module.finrank_pi, card_treeNode]

def treeQFun (k : Type u) [Field k] (m : ℕ) (b : Bool) (f : TreeSpace k m) : TreeNode m → k
  | ⟨[], _⟩ => 0
  | ⟨b' :: w, hu⟩ => if b' = b then f ⟨w, Nat.lt_of_succ_lt hu⟩ else 0

lemma treeQFun_add (k : Type u) [Field k] (m : ℕ) (b : Bool) (f g : TreeSpace k m) :
    treeQFun k m b (f + g) = treeQFun k m b f + treeQFun k m b g := by
  funext ⟨w, hu⟩
  cases w with
  | nil => change (0 : k) = 0 + 0; rw [add_zero]
  | cons b' tl =>
    change (if b' = b then f _ + g _ else 0) =
      (if b' = b then f _ else 0) + (if b' = b then g _ else 0)
    by_cases h : b' = b
    · rw [if_pos h, if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, if_neg h, add_zero]

lemma treeQFun_smul (k : Type u) [Field k] (m : ℕ) (b : Bool) (c : k) (f : TreeSpace k m) :
    treeQFun k m b (c • f) = c • treeQFun k m b f := by
  funext ⟨w, hu⟩
  cases w with
  | nil => change (0 : k) = c * 0; rw [mul_zero]
  | cons b' tl =>
    change (if b' = b then c * f _ else 0) = c * (if b' = b then f _ else 0)
    by_cases h : b' = b
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, mul_zero]

def treeQOp (k : Type u) [Field k] (m : ℕ) (b : Bool) : Module.End k (TreeSpace k m) where
  toFun := treeQFun k m b
  map_add' := treeQFun_add k m b
  map_smul' := treeQFun_smul k m b

def treePFun (k : Type u) [Field k] (m : ℕ) (b : Bool) (f : TreeSpace k m) (u : TreeNode m) : k :=
  if h : u.1.length + 1 < m then f ⟨b :: u.1, h⟩ else 0

lemma treePFun_add (k : Type u) [Field k] (m : ℕ) (b : Bool) (f g : TreeSpace k m) :
    treePFun k m b (f + g) = treePFun k m b f + treePFun k m b g := by
  funext u
  change (if h : u.1.length + 1 < m then f ⟨b :: u.1, h⟩ + g ⟨b :: u.1, h⟩ else 0) =
    (if h : u.1.length + 1 < m then f ⟨b :: u.1, h⟩ else 0) +
    (if h : u.1.length + 1 < m then g ⟨b :: u.1, h⟩ else 0)
  by_cases h : u.1.length + 1 < m
  · rw [dif_pos h, dif_pos h, dif_pos h]
  · rw [dif_neg h, dif_neg h, dif_neg h, add_zero]

lemma treePFun_smul (k : Type u) [Field k] (m : ℕ) (b : Bool) (c : k) (f : TreeSpace k m) :
    treePFun k m b (c • f) = c • treePFun k m b f := by
  funext u
  change (if h : u.1.length + 1 < m then c * f ⟨b :: u.1, h⟩ else 0) =
    c * (if h : u.1.length + 1 < m then f ⟨b :: u.1, h⟩ else 0)
  by_cases h : u.1.length + 1 < m
  · rw [dif_pos h, dif_pos h]
  · rw [dif_neg h, dif_neg h, mul_zero]

def treePOp (k : Type u) [Field k] (m : ℕ) (b : Bool) : Module.End k (TreeSpace k m) where
  toFun := treePFun k m b
  map_add' := treePFun_add k m b
  map_smul' := treePFun_smul k m b

lemma treeZOp_add {k : Type u} [Field k] (P : ShiftParams k) (m : ℕ) (f g : TreeSpace k m) :
    (fun u : TreeNode m => P.σ ((u.1.length : ℤ) - ((m : ℤ) - 1)) * (f + g) u) =
      (fun u => P.σ ((u.1.length : ℤ) - ((m : ℤ) - 1)) * f u) +
      (fun u => P.σ ((u.1.length : ℤ) - ((m : ℤ) - 1)) * g u) := by
  funext u; exact mul_add _ (f u) (g u)

lemma treeZOp_smul {k : Type u} [Field k] (P : ShiftParams k) (m : ℕ) (c : k)
    (f : TreeSpace k m) :
    (fun u : TreeNode m => P.σ ((u.1.length : ℤ) - ((m : ℤ) - 1)) * (c • f) u) =
      c • (fun u => P.σ ((u.1.length : ℤ) - ((m : ℤ) - 1)) * f u) := by
  funext u; exact mul_left_comm _ c (f u)

def treeZOp {k : Type u} [Field k] (P : ShiftParams k) (m : ℕ) :
    Module.End k (TreeSpace k m) where
  toFun f u := P.σ ((u.1.length : ℤ) - ((m : ℤ) - 1)) * f u
  map_add' := treeZOp_add P m
  map_smul' := treeZOp_smul P m

lemma treePOp_mul_treeQOp (k : Type u) [Field k] (m : ℕ) (b₁ b₂ : Bool)
    (f : TreeSpace k m) (u : TreeNode m) :
    (treePOp k m b₁ * treeQOp k m b₂) f u =
      if b₁ = b₂ then (if u.1.length + 1 < m then f u else 0) else 0 := by
  change treePFun k m b₁ (treeQFun k m b₂ f) u = _
  dsimp [treePFun]
  by_cases hlen : u.1.length + 1 < m
  · rw [dif_pos hlen]
    change (if b₁ = b₂ then f u else 0) = _
    by_cases hb : b₁ = b₂ <;> simp [hb, hlen]
  · rw [dif_neg hlen]
    by_cases hb : b₁ = b₂ <;> simp [hb, hlen]

lemma isTuple_treeOps {k : Type u} [Field k] (P : ShiftParams k) (m : ℕ) :
    IsShiftLeavittTuple P (treeQOp k m false) (treeQOp k m true)
      (treePOp k m false) (treePOp k m true) (treeZOp P m) where
  p₀_q₁ := by
    refine LinearMap.ext fun f => funext fun u => ?_
    simp [treePOp_mul_treeQOp]
  p₁_q₀ := by
    refine LinearMap.ext fun f => funext fun u => ?_
    simp [treePOp_mul_treeQOp]
  p₀_q₀_eq := by
    refine LinearMap.ext fun f => funext fun u => ?_
    simp [treePOp_mul_treeQOp]
  q₀_p₀_q₀ := by
    refine LinearMap.ext fun f => funext fun u => ?_
    change treeQOp k m false ((treePOp k m false * treeQOp k m false) f) u =
      treeQOp k m false f u
    rcases u with ⟨_ | ⟨b', w⟩, hu⟩
    · rfl
    · dsimp [treeQOp, treeQFun]
      by_cases hb : b' = false
      · subst hb
        have hmul := treePOp_mul_treeQOp k m false false f ⟨w, Nat.lt_of_succ_lt hu⟩
        rw [if_pos rfl, if_pos (show w.length + 1 < m from hu)] at hmul
        exact hmul
      · simp [hb]
  p₀_q₀_p₀ := by
    refine LinearMap.ext fun f => funext fun u => ?_
    change (treePOp k m false * treeQOp k m false) (treePOp k m false f) u =
      treePOp k m false f u
    rw [treePOp_mul_treeQOp]
    dsimp [treePOp, treePFun]
    by_cases hlen : u.1.length + 1 < m <;> simp [hlen]
  q₁_p₁_q₁ := by
    refine LinearMap.ext fun f => funext fun u => ?_
    change treeQOp k m true ((treePOp k m true * treeQOp k m true) f) u =
      treeQOp k m true f u
    rcases u with ⟨_ | ⟨b', w⟩, hu⟩
    · rfl
    · dsimp [treeQOp, treeQFun]
      by_cases hb : b' = true
      · subst hb
        have hmul := treePOp_mul_treeQOp k m true true f ⟨w, Nat.lt_of_succ_lt hu⟩
        rw [if_pos rfl, if_pos (show w.length + 1 < m from hu)] at hmul
        exact hmul
      · simp [hb]
  p₁_q₁_p₁ := by
    refine LinearMap.ext fun f => funext fun u => ?_
    change (treePOp k m true * treeQOp k m true) (treePOp k m true f) u =
      treePOp k m true f u
    rw [treePOp_mul_treeQOp]
    dsimp [treePOp, treePFun]
    by_cases hlen : u.1.length + 1 < m <;> simp [hlen]
  z_q₀ := by
    refine LinearMap.ext fun f => funext fun u => ?_
    rcases u with ⟨_ | ⟨b', w⟩, hu⟩
    · simp [treeZOp, treeQOp, treeQFun]
    · by_cases hb : b' = false
      · subst hb
        simp only [Module.End.mul_apply, LinearMap.add_apply, Algebra.algebraMap_eq_smul_one,
          LinearMap.smul_apply, Module.End.one_apply, treeZOp, treeQOp, treeQFun,
          LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, List.length_cons]
        change P.σ (((w.length + 1 : ℕ) : ℤ) - ((m : ℤ) - 1)) * f ⟨w, Nat.lt_of_succ_lt hu⟩ =
          (P.α : k) * (P.σ ((w.length : ℤ) - ((m : ℤ) - 1)) * f ⟨w, Nat.lt_of_succ_lt hu⟩) +
            P.β * f ⟨w, Nat.lt_of_succ_lt hu⟩
        have hidx : ((w.length + 1 : ℕ) : ℤ) - ((m : ℤ) - 1) =
            ((w.length : ℤ) - ((m : ℤ) - 1)) + 1 := by push_cast; ring
        rw [hidx, ← P.σ_step, add_mul, mul_assoc]
      · change P.σ _ * (if b' = false then _ else 0) = if b' = false then _ else 0
        simp [hb]
  z_q₁ := by
    refine LinearMap.ext fun f => funext fun u => ?_
    rcases u with ⟨_ | ⟨b', w⟩, hu⟩
    · simp [treeZOp, treeQOp, treeQFun]
    · by_cases hb : b' = true
      · subst hb
        simp only [Module.End.mul_apply, LinearMap.add_apply, Algebra.algebraMap_eq_smul_one,
          LinearMap.smul_apply, Module.End.one_apply, treeZOp, treeQOp, treeQFun,
          LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, List.length_cons]
        change P.σ (((w.length + 1 : ℕ) : ℤ) - ((m : ℤ) - 1)) * f ⟨w, Nat.lt_of_succ_lt hu⟩ =
          (P.α : k) * (P.σ ((w.length : ℤ) - ((m : ℤ) - 1)) * f ⟨w, Nat.lt_of_succ_lt hu⟩) +
            P.β * f ⟨w, Nat.lt_of_succ_lt hu⟩
        have hidx : ((w.length + 1 : ℕ) : ℤ) - ((m : ℤ) - 1) =
            ((w.length : ℤ) - ((m : ℤ) - 1)) + 1 := by push_cast; ring
        rw [hidx, ← P.σ_step, add_mul, mul_assoc]
      · change P.σ _ * (if b' = true then _ else 0) = if b' = true then _ else 0
        simp [hb]
  z_p₀ := by
    refine LinearMap.ext fun f => funext fun u => ?_
    by_cases hlen : u.1.length + 1 < m
    · simp only [Module.End.mul_apply, LinearMap.sub_apply, Algebra.algebraMap_eq_smul_one,
        LinearMap.smul_apply, Module.End.one_apply, treeZOp, treePOp, treePFun,
        LinearMap.coe_mk, AddHom.coe_mk, dif_pos hlen]
      change P.σ ((u.1.length : ℤ) - ((m : ℤ) - 1)) * f ⟨false :: u.1, hlen⟩ =
        ((P.α⁻¹ : kˣ) : k) *
          (P.σ (((u.1.length + 1 : ℕ) : ℤ) - ((m : ℤ) - 1)) * f ⟨false :: u.1, hlen⟩ -
            P.β * f ⟨false :: u.1, hlen⟩)
      have hidx : ((u.1.length + 1 : ℕ) : ℤ) - ((m : ℤ) - 1) =
          ((u.1.length : ℤ) - ((m : ℤ) - 1)) + 1 := by push_cast; ring
      have hp := P.σ_pred (((u.1.length : ℤ) - ((m : ℤ) - 1)) + 1)
      rw [add_sub_cancel_right] at hp
      rw [hidx, ← sub_mul, ← mul_assoc, hp]
    · change P.σ _ * (if h : u.1.length + 1 < m then f ⟨false :: u.1, h⟩ else 0) =
        if h : u.1.length + 1 < m then _ else 0
      simp [hlen]
  z_p₁ := by
    refine LinearMap.ext fun f => funext fun u => ?_
    by_cases hlen : u.1.length + 1 < m
    · simp only [Module.End.mul_apply, LinearMap.sub_apply, Algebra.algebraMap_eq_smul_one,
        LinearMap.smul_apply, Module.End.one_apply, treeZOp, treePOp, treePFun,
        LinearMap.coe_mk, AddHom.coe_mk, dif_pos hlen]
      change P.σ ((u.1.length : ℤ) - ((m : ℤ) - 1)) * f ⟨true :: u.1, hlen⟩ =
        ((P.α⁻¹ : kˣ) : k) *
          (P.σ (((u.1.length + 1 : ℕ) : ℤ) - ((m : ℤ) - 1)) * f ⟨true :: u.1, hlen⟩ -
            P.β * f ⟨true :: u.1, hlen⟩)
      have hidx : ((u.1.length + 1 : ℕ) : ℤ) - ((m : ℤ) - 1) =
          ((u.1.length : ℤ) - ((m : ℤ) - 1)) + 1 := by push_cast; ring
      have hp := P.σ_pred (((u.1.length : ℤ) - ((m : ℤ) - 1)) + 1)
      rw [add_sub_cancel_right] at hp
      rw [hidx, ← sub_mul, ← mul_assoc, hp]
    · change P.σ _ * (if h : u.1.length + 1 < m then f ⟨true :: u.1, h⟩ else 0) =
        if h : u.1.length + 1 < m then _ else 0
      simp [hlen]
  z_leaf := by
    refine LinearMap.ext fun f => funext fun u => ?_
    have hleaf : ((1 - treePOp k m false * treeQOp k m false) f) u =
        if u.1.length + 1 < m then 0 else f u := by
      change f u - (treePOp k m false * treeQOp k m false) f u = _
      rw [treePOp_mul_treeQOp]
      by_cases hlen : u.1.length + 1 < m <;> simp [hlen]
    set g := (1 - treePOp k m false * treeQOp k m false) f
    change P.σ ((u.1.length : ℤ) - ((m : ℤ) - 1)) * g u - P.σ 0 * g u = 0
    rw [← sub_mul, show g u = if u.1.length + 1 < m then 0 else f u from hleaf]
    by_cases hlen : u.1.length + 1 < m
    · simp [hlen]
    · have hu : u.1.length < m := u.2
      have heq : u.1.length = m - 1 := by omega
      have hzero : (u.1.length : ℤ) - ((m : ℤ) - 1) = 0 := by omega
      simp [hlen, hzero]

/-- The depth-`m` complete binary-tree representation
`ρ_m : ShiftLeavitt P →ₐ[k] End_k(TreeSpace k m)`. -/
noncomputable def treeRep {k : Type u} [Field k] (P : ShiftParams k) (m : ℕ) :
    ShiftLeavitt P →ₐ[k] Module.End k (TreeSpace k m) :=
  ShiftLeavitt.liftAlgHom (isTuple_treeOps P m)

/-- Type wrapper equipping `TreeSpace k m` with its left `ShiftLeavitt P`-module structure `S_m`. -/
def TreeModule {k : Type u} [Field k] (_ : ShiftParams k) (m : ℕ) : Type u :=
  TreeSpace k m

instance instAddCommGroupTreeModule {k : Type u} [Field k] (P : ShiftParams k) (m : ℕ) :
    AddCommGroup (TreeModule P m) :=
  inferInstanceAs (AddCommGroup (TreeSpace k m))

instance instModuleFieldTreeModule {k : Type u} [Field k] (P : ShiftParams k) (m : ℕ) :
    Module k (TreeModule P m) :=
  inferInstanceAs (Module k (TreeSpace k m))

noncomputable instance instModuleShiftLeavittTreeModule {k : Type u} [Field k]
    (P : ShiftParams k) (m : ℕ) : Module (ShiftLeavitt P) (TreeModule P m) :=
  Module.compHom (TreeSpace k m) (treeRep P m).toRingHom

instance instIsScalarTowerTreeModule {k : Type u} [Field k] (P : ShiftParams k) (m : ℕ) :
    IsScalarTower k (ShiftLeavitt P) (TreeModule P m) where
  smul_assoc c a f :=
    show treeRep P m (c • a) f = c • treeRep P m a f from map_smul (treeRep P m) c a ▸ rfl

instance instFiniteDimensionalTreeModule {k : Type u} [Field k] (P : ShiftParams k) (m : ℕ) :
    FiniteDimensional k (TreeModule P m) :=
  inferInstanceAs (FiniteDimensional k (TreeSpace k m))

/-- `TreeModule P m` packaged as an object of `ModuleCat.{u} (ShiftLeavitt P)`. -/
noncomputable def treeModuleCat {k : Type u} [Field k] (P : ShiftParams k) (m : ℕ) :
    ModuleCat.{u} (ShiftLeavitt P) :=
  ModuleCat.of (ShiftLeavitt P) (TreeModule P m)

/-- Standard basis vector `e_u` of `TreeSpace k m` supported at vertex `u : TreeNode m`. -/
noncomputable def treeBasis (k : Type u) [Field k] (m : ℕ) (u : TreeNode m) : TreeSpace k m :=
  Pi.single u 1

section TreeModuleProps

variable {k : Type u} [Field k] (P : ShiftParams k)

/-- The `k`-dimension of the binary-tree module `S_m` is `2^m - 1`. -/
theorem finrank_treeModule (m : ℕ) : Module.finrank k (TreeModule P m) = 2 ^ m - 1 :=
  finrank_treeSpace k m

lemma nontrivial_treeModule {m : ℕ} (hm : 1 ≤ m) : Nontrivial (TreeModule P m) := by
  have : Nonempty (TreeNode m) := nonempty_treeNode hm
  exact inferInstanceAs (Nontrivial (TreeNode m → k))

@[simp]
lemma treeBasis_eval {m : ℕ} (u v : TreeNode m) :
    treeBasis k m u v = if v = u then 1 else 0 := by
  dsimp [treeBasis]
  exact Pi.single_apply u (1 : k) v

lemma treeRep_qGen_basis {m : ℕ} (b : Bool) (u : TreeNode m) :
    treeRep P m (ShiftLeavitt.qGen P b) (treeBasis k m u) =
      if h : u.1.length + 1 < m then treeBasis k m ⟨b :: u.1, h⟩ else 0 := by
  have hrep : treeRep P m (ShiftLeavitt.qGen P b) = treeQOp k m b := by
    cases b <;> simp [treeRep, ShiftLeavitt.qGen]
  rw [hrep]
  funext v
  have haux : ∀ (vw : List Bool) (hv : vw.length < m),
      treeQFun k m b (treeBasis k m u) ⟨vw, hv⟩ =
        (if h : u.1.length + 1 < m then treeBasis k m (⟨b :: u.1, h⟩ : TreeNode m) else 0)
          (⟨vw, hv⟩ : TreeNode m) := by
    intro vw hv
    cases vw with
    | nil =>
      let vN : TreeNode m := ⟨[], hv⟩
      change (0 : k) =
        (if h : u.1.length + 1 < m then treeBasis k m (⟨b :: u.1, h⟩ : TreeNode m) else 0) vN
      by_cases h : u.1.length + 1 < m
      · let uN : TreeNode m := ⟨b :: u.1, h⟩
        change (0 : k) = (if h' : u.1.length + 1 < m then treeBasis k m uN else 0) vN
        rw [dif_pos h, treeBasis_eval,
          if_neg (fun heq => by cases congrArg Subtype.val heq)]
      · rw [dif_neg h]; rfl
    | cons b' w =>
      let wN : TreeNode m := ⟨w, Nat.lt_of_succ_lt hv⟩
      let vN : TreeNode m := ⟨b' :: w, hv⟩
      change (if b' = b then treeBasis k m u wN else 0) =
        (if h : u.1.length + 1 < m then treeBasis k m (⟨b :: u.1, h⟩ : TreeNode m) else 0) vN
      by_cases h : u.1.length + 1 < m
      · let uN : TreeNode m := ⟨b :: u.1, h⟩
        rw [dif_pos h]
        change (if b' = b then treeBasis k m u wN else 0) = treeBasis k m uN vN
        rw [treeBasis_eval, treeBasis_eval]
        by_cases hb : b' = b
        · subst hb
          rw [if_pos rfl]
          by_cases hw : w = u.1
          · have h1 : wN = u := Subtype.ext hw
            have h2 : vN = uN := Subtype.ext (congrArg (b' :: ·) hw)
            rw [if_pos h1, if_pos h2]
          · have h1 : wN ≠ u := fun heq => hw (congrArg Subtype.val heq)
            have h2 : vN ≠ uN := fun heq => hw (List.cons.inj (congrArg Subtype.val heq)).2
            rw [if_neg h1, if_neg h2]
        · have h2 : vN ≠ uN := fun heq => hb (List.cons.inj (congrArg Subtype.val heq)).1
          rw [if_neg hb, if_neg h2]
      · rw [dif_neg h]; change _ = (0 : k)
        by_cases hb : b' = b
        · subst hb
          rw [if_pos rfl, treeBasis_eval, if_neg]
          intro heq
          have hw : w = u.1 := congrArg Subtype.val heq
          subst hw; exact h hv
        · rw [if_neg hb]
  exact haux v.1 v.2

lemma treeRep_pGen_basis {m : ℕ} (b : Bool) (u : TreeNode m) :
    treeRep P m (ShiftLeavitt.pGen P b) (treeBasis k m u) =
      match u.1, u.2 with
      | [], _ => 0
      | b' :: w, hu =>
        if b' = b then treeBasis k m ⟨w, Nat.lt_of_succ_lt hu⟩ else 0 := by
  have hrep : treeRep P m (ShiftLeavitt.pGen P b) = treePOp k m b := by
    cases b <;> simp [treeRep, ShiftLeavitt.pGen]
  rw [hrep]
  have haux : ∀ (uw : List Bool) (hu : uw.length < m) (v : TreeNode m),
      treePFun k m b (treeBasis k m (⟨uw, hu⟩ : TreeNode m)) v =
        (match uw, hu with
          | [], _ => (0 : TreeSpace k m)
          | b' :: w, hu' =>
            if b' = b then treeBasis k m (⟨w, Nat.lt_of_succ_lt hu'⟩ : TreeNode m) else 0) v := by
    intro uw hu v
    cases uw with
    | nil =>
      let uN : TreeNode m := ⟨[], hu⟩
      by_cases hlen : v.1.length + 1 < m
      · let vN : TreeNode m := ⟨b :: v.1, hlen⟩
        change (if h : v.1.length + 1 < m then
            treeBasis k m uN (⟨b :: v.1, h⟩ : TreeNode m) else 0) = 0
        rw [dif_pos hlen]
        change treeBasis k m uN vN = 0
        rw [treeBasis_eval, if_neg (fun heq => by cases congrArg Subtype.val heq)]
      · dsimp [treePFun]; rw [dif_neg hlen]
    | cons b' w =>
      let uN : TreeNode m := ⟨b' :: w, hu⟩
      let wN : TreeNode m := ⟨w, Nat.lt_of_succ_lt hu⟩
      by_cases hb : b' = b
      · subst hb
        by_cases hlen : v.1.length + 1 < m
        · let vN : TreeNode m := ⟨b' :: v.1, hlen⟩
          dsimp [treePFun]
          rw [dif_pos hlen, if_pos rfl]
          change treeBasis k m uN vN = treeBasis k m wN v
          rw [treeBasis_eval, treeBasis_eval]
          by_cases hv : v.1 = w
          · have h1 : vN = uN := Subtype.ext (congrArg (b' :: ·) hv)
            have h2 : v = wN := Subtype.ext hv
            rw [if_pos h1, if_pos h2]
          · have h1 : vN ≠ uN := fun heq => hv (List.cons.inj (congrArg Subtype.val heq)).2
            have h2 : v ≠ wN := fun heq => hv (congrArg Subtype.val heq)
            rw [if_neg h1, if_neg h2]
        · dsimp [treePFun]
          rw [dif_neg hlen, if_pos rfl]
          change (0 : k) = treeBasis k m wN v
          rw [treeBasis_eval, if_neg]
          intro heq
          have hv : v.1 = w := congrArg Subtype.val heq
          subst hv; exact hlen hu
      · dsimp [treePFun]
        rw [if_neg hb]
        by_cases hlen : v.1.length + 1 < m
        · let vN : TreeNode m := ⟨b :: v.1, hlen⟩
          rw [dif_pos hlen]
          change treeBasis k m uN vN = 0
          have h1 : vN ≠ uN := fun heq => hb (List.cons.inj (congrArg Subtype.val heq)).1.symm
          rw [treeBasis_eval, if_neg h1]
        · rw [dif_neg hlen]; rfl
  funext v
  exact haux u.1 u.2 v

lemma treeRep_rootIdem_basis {m : ℕ} (u : TreeNode m) :
    treeRep P m (ShiftLeavitt.rootIdem P) (treeBasis k m u) =
      if u.1 = [] then treeBasis k m u else 0 := by
  dsimp [ShiftLeavitt.rootIdem]
  simp only [map_sub, map_one, map_mul, LinearMap.sub_apply, Module.End.one_apply,
    Module.End.mul_apply]
  change treeBasis k m u -
      treeRep P m (ShiftLeavitt.qGen P false)
        (treeRep P m (ShiftLeavitt.pGen P false) (treeBasis k m u)) -
      treeRep P m (ShiftLeavitt.qGen P true)
        (treeRep P m (ShiftLeavitt.pGen P true) (treeBasis k m u)) = _
  rw [treeRep_pGen_basis, treeRep_pGen_basis]
  rcases u with ⟨_ | ⟨b', w⟩, hu⟩
  · simp
  · have hw : w.length + 1 < m := hu
    cases b'
    · simp only [↓reduceIte, Bool.false_eq_true, map_zero, sub_zero, reduceCtorEq]
      have hq := treeRep_qGen_basis P false ⟨w, Nat.lt_of_succ_lt hu⟩
      rw [dif_pos hw] at hq
      rw [hq, sub_self]
    · simp only [Bool.true_eq_false, ↓reduceIte, map_zero, sub_zero, reduceCtorEq]
      have hq := treeRep_qGen_basis P true ⟨w, Nat.lt_of_succ_lt hu⟩
      rw [dif_pos hw] at hq
      rw [hq, sub_self]

lemma treeRep_qWord_root {m : ℕ} (hm : 1 ≤ m) (w : List Bool) (hw : w.length < m) :
    treeRep P m (ShiftLeavitt.qWord P w) (treeBasis k m ⟨[], hm⟩) =
      treeBasis k m ⟨w, hw⟩ := by
  induction w with
  | nil => simp [ShiftLeavitt.qWord]
  | cons b w ih =>
    have hw' : w.length < m := Nat.lt_of_succ_lt hw
    have h1 := treeRep_qGen_basis P b ⟨w, hw'⟩
    rw [dif_pos (show w.length + 1 < m from hw)] at h1
    rw [ShiftLeavitt.qWord, map_mul, Module.End.mul_apply, ih hw', h1]

lemma treeRep_rootIdem_pWord_basis {m : ℕ} (hm : 1 ≤ m) (v : List Bool) (u : TreeNode m) :
    treeRep P m (ShiftLeavitt.rootIdem P * ShiftLeavitt.pWord P v) (treeBasis k m u) =
      if u.1 = v then treeBasis k m ⟨[], hm⟩ else 0 := by
  induction v generalizing u with
  | nil =>
    simp only [ShiftLeavitt.pWord, mul_one, treeRep_rootIdem_basis]
    by_cases hu : u.1 = []
    · have heq : u = ⟨[], hm⟩ := Subtype.ext hu
      rw [if_pos hu, if_pos hu, heq]
    · rw [if_neg hu, if_neg hu]
  | cons b v ih =>
    rw [ShiftLeavitt.pWord, ← mul_assoc, map_mul, Module.End.mul_apply, treeRep_pGen_basis]
    rcases u with ⟨_ | ⟨b', w⟩, hu⟩
    · simp
    · by_cases hb : b' = b
      · subst hb
        simp only [↓reduceIte, List.cons.injEq, true_and]
        exact ih ⟨w, Nat.lt_of_succ_lt hu⟩
      · simp [hb]

/-- Exact matrix-unit formula: on `S_m`, `qWord u · rootIdem · pWord v` acts as the elementary
matrix unit `E_{u, v}` sending `e_v ↦ e_u` and all other basis vectors to `0`. -/
theorem treeRep_matrixUnit {m : ℕ} (hm : 1 ≤ m) (u v x : TreeNode m) :
    treeRep P m (ShiftLeavitt.qWord P u.1 * ShiftLeavitt.rootIdem P * ShiftLeavitt.pWord P v.1)
        (treeBasis k m x) =
      if x = v then treeBasis k m u else 0 := by
  rw [mul_assoc, map_mul, Module.End.mul_apply, treeRep_rootIdem_pWord_basis P hm]
  by_cases hxv : x = v
  · subst hxv
    rw [if_pos rfl, if_pos rfl]; exact treeRep_qWord_root P hm u.1 u.2
  · have hne : x.1 ≠ v.1 := fun h => hxv (Subtype.ext h)
    rw [if_neg hne, if_neg hxv, map_zero]

private lemma eq_sum_treeBasis {m : ℕ} (f : TreeSpace k m) :
    f = ∑ x : TreeNode m, f x • treeBasis k m x := by
  funext y
  simp [treeBasis, Pi.single_apply]

/-- For every `m ≥ 1`, the representation `ρ_m : ShiftLeavitt P →ₐ[k] End_k(S_m)` is surjective. -/
theorem treeRep_surjective {m : ℕ} (hm : 1 ≤ m) :
    Function.Surjective (treeRep P m) := by
  intro T
  refine ⟨∑ u : TreeNode m, ∑ v : TreeNode m,
    algebraMap k (ShiftLeavitt P) (T (treeBasis k m v) u) *
      (ShiftLeavitt.qWord P u.1 * ShiftLeavitt.rootIdem P * ShiftLeavitt.pWord P v.1), ?_⟩
  refine LinearMap.ext fun f => funext fun y => ?_
  have hf := eq_sum_treeBasis f
  conv_rhs => rw [hf]
  conv_lhs => rw [hf]
  simp only [map_sum, map_smul, map_mul, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  have hmat : ∀ (u v x : TreeNode m),
      (treeRep P m (ShiftLeavitt.qWord P u.1) *
        treeRep P m (ShiftLeavitt.rootIdem P) *
        treeRep P m (ShiftLeavitt.pWord P v.1)) (treeBasis k m x) =
      if x = v then treeBasis k m u else 0 := fun u v x => by
    rw [← map_mul, ← map_mul]; exact treeRep_matrixUnit P hm u v x
  simp only [hmat]
  simp only [apply_ite (fun g : TreeSpace k m => g y), Pi.zero_apply, treeBasis_eval,
    mul_ite, mul_one, mul_zero, Finset.mul_sum]
  simp

/-- For every `m ≥ 1`, the complete binary-tree module `S_m` is simple over `ShiftLeavitt P`. -/
theorem isSimpleModule_treeModule {m : ℕ} (hm : 1 ≤ m) :
    IsSimpleModule (ShiftLeavitt P) (TreeModule P m) := by
  have : Nontrivial (TreeModule P m) := nontrivial_treeModule P hm
  refine (isSimpleModule_iff _ _).mpr ⟨fun N => ?_⟩
  by_cases hN : N = ⊥
  · left; exact hN
  · right
    rw [eq_top_iff]
    obtain ⟨g, hg, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
    intro f _
    let g' : TreeSpace k m := g
    have hex : ∃ v : TreeNode m, g' v ≠ 0 := by
      by_contra hall
      exact hg0 (funext fun v => not_not.mp fun hv => hall ⟨v, hv⟩)
    obtain ⟨v, hv⟩ := hex
    let T : Module.End k (TreeSpace k m) :=
      { toFun := fun h => ((g' v)⁻¹ * h v) • (f : TreeSpace k m)
        map_add' := fun h₁ h₂ => funext fun u => by
          let f' : TreeSpace k m := f
          change ((g' v)⁻¹ * (h₁ v + h₂ v)) * f' u =
            ((g' v)⁻¹ * h₁ v) * f' u + ((g' v)⁻¹ * h₂ v) * f' u
          ring
        map_smul' := fun c h => funext fun u => by
          let f' : TreeSpace k m := f
          change ((g' v)⁻¹ * (c * h v)) * f' u = c * (((g' v)⁻¹ * h v) * f' u)
          ring }
    obtain ⟨a, ha⟩ := treeRep_surjective P hm T
    have hag : a • g = f := by
      change treeRep P m a g' = f
      rw [ha]
      change ((g' v)⁻¹ * g' v) • (f : TreeSpace k m) = (f : TreeSpace k m)
      rw [inv_mul_cancel₀ hv, one_smul]
    exact hag ▸ N.smul_mem a hg

/-- Absolute simplicity of `S_m`: every `ShiftLeavitt P`-linear endomorphism of `S_m` (`m ≥ 1`) is
scalar multiplication by a unique element of `k`. -/
theorem treeModule_end_eq_smul {m : ℕ} (hm : 1 ≤ m)
    (φ : Module.End (ShiftLeavitt P) (TreeModule P m)) :
    ∃ c : k, ∀ f : TreeModule P m, φ f = c • f := by
  let u₀ : TreeNode m := ⟨[], hm⟩
  let e₀ : TreeModule P m := treeBasis k m u₀
  refine ⟨(φ e₀ : TreeSpace k m) u₀, fun f => ?_⟩
  let T : Module.End k (TreeSpace k m) :=
    { toFun := fun h => h u₀ • (f : TreeSpace k m)
      map_add' := fun h₁ h₂ => add_smul (h₁ u₀) (h₂ u₀) (f : TreeSpace k m)
      map_smul' := fun c h => funext fun v => by
        let f' : TreeSpace k m := f
        change (c * h u₀) * f' v = c * (h u₀ * f' v)
        exact mul_assoc c (h u₀) (f' v) }
  obtain ⟨a, ha⟩ := treeRep_surjective P hm T
  have hae : a • e₀ = f := by
    change treeRep P m a (treeBasis k m u₀) = f
    rw [ha]
    change (treeBasis k m u₀ u₀) • (f : TreeSpace k m) = (f : TreeSpace k m)
    rw [treeBasis_eval, if_pos rfl, one_smul]
  have hφ : φ f = a • φ e₀ := by
    rw [← hae, map_smul]
  rw [hφ]
  change treeRep P m a (φ e₀) = ((φ e₀ : TreeSpace k m) u₀) • (f : TreeSpace k m)
  rw [ha]; rfl

lemma scalarEnd_injective {m : ℕ} (hm : 1 ≤ m) {c₁ c₂ : k}
    (h : (c₁ • (1 : Module.End (ShiftLeavitt P) (TreeModule P m))) = c₂ • 1) : c₁ = c₂ := by
  let u₀ : TreeNode m := ⟨[], hm⟩
  have hev : (c₁ • (treeBasis k m u₀ : TreeSpace k m)) u₀ =
      (c₂ • (treeBasis k m u₀ : TreeSpace k m)) u₀ :=
    congrFun (LinearMap.congr_fun h (treeBasis k m u₀)) u₀
  simpa [treeBasis] using hev

lemma scalarEnd_bijective {m : ℕ} (hm : 1 ≤ m) :
    Function.Bijective (Algebra.ofId k (Module.End (ShiftLeavitt P) (TreeModule P m))) :=
  ⟨fun _ _ h => scalarEnd_injective P hm (by simpa [Algebra.algebraMap_eq_smul_one] using h),
    fun φ => by
      obtain ⟨c, hc⟩ := treeModule_end_eq_smul P hm φ
      refine ⟨c, ?_⟩
      ext f
      simpa [Algebra.algebraMap_eq_smul_one] using (hc f).symm⟩

/-- Canonical `k`-algebra isomorphism `k ≃ₐ[k] End_{ShiftLeavitt P}(S_m)` for every `m ≥ 1`
(showing that every `S_m` is an absolutely simple brick). -/
noncomputable def treeModule_end_algEquiv {m : ℕ} (hm : 1 ≤ m) :
    k ≃ₐ[k] Module.End (ShiftLeavitt P) (TreeModule P m) :=
  AlgEquiv.ofBijective (Algebra.ofId k (Module.End (ShiftLeavitt P) (TreeModule P m)))
    (scalarEnd_bijective P hm)

/-- For every `m ≥ 1`, `treeModuleCat P m` is finite-dimensional over `k` and indecomposable. -/
theorem isFiniteDimensional_and_indecomposable_treeModuleCat {m : ℕ} (hm : 1 ≤ m) :
    IsFiniteDimensional k (treeModuleCat P m) ∧ IsIndecomposableModule (treeModuleCat P m) := by
  refine ⟨(isFiniteDimensional_iff (k := k) (A := ShiftLeavitt P)
    (M := TreeModule P m)).mpr inferInstance, nontrivial_treeModule P hm, fun e he => ?_⟩
  let e' : Module.End (ShiftLeavitt P) (TreeModule P m) := e
  obtain ⟨c, hc⟩ := treeModule_end_eq_smul P hm e'
  let u₀ : TreeNode m := ⟨[], hm⟩
  let e₀ : TreeModule P m := treeBasis k m u₀
  have hc2 : c * c = c := by
    have h1 : (e' (e' e₀) : TreeSpace k m) u₀ = (e' e₀ : TreeSpace k m) u₀ :=
      congrFun (LinearMap.congr_fun he e₀) u₀
    have h2 : (e' (e' e₀) : TreeSpace k m) u₀ = c * c := by
      rw [hc (e' e₀), hc e₀]
      change c * (c * treeBasis k m u₀ u₀) = c * c
      rw [treeBasis_eval, if_pos rfl, mul_one]
    have h3 : (e' e₀ : TreeSpace k m) u₀ = c := by
      rw [hc e₀]
      change c * treeBasis k m u₀ u₀ = c
      rw [treeBasis_eval, if_pos rfl, mul_one]
    exact h2.symm.trans (h1.trans h3)
  have h01 : c = 0 ∨ c = 1 :=
    (mul_eq_zero.mp (show c * (c - 1) = 0 by rw [mul_sub, mul_one, hc2, sub_self])).imp id
      sub_eq_zero.mp
  rcases h01 with rfl | rfl
  · left; refine LinearMap.ext fun (f : TreeModule P m) => ?_; exact (hc f).trans (zero_smul k f)
  · right; refine LinearMap.ext fun (f : TreeModule P m) => ?_; exact (hc f).trans (one_smul k f)

/-- Two binary-tree modules `S_{m₁}` and `S_{m₂}` (`m₁, m₂ ≥ 1`) are isomorphic over
`ShiftLeavitt P` if and only if `m₁ = m₂`. -/
theorem treeModule_nonempty_equiv_iff {m₁ m₂ : ℕ} :
    Nonempty (treeModuleCat P m₁ ≃ₗ[ShiftLeavitt P] treeModuleCat P m₂) ↔ m₁ = m₂ := by
  refine ⟨fun ⟨e⟩ => ?_, fun h => h ▸ ⟨LinearEquiv.refl _ _⟩⟩
  have hfr := finrank_eq_of_algLinearEquiv (k := k) e
  rw [treeModuleCat, treeModuleCat, finrank_compHom_eq, finrank_compHom_eq,
    finrank_treeModule, finrank_treeModule] at hfr
  have h1 : 1 ≤ 2 ^ m₁ := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ m₂ := Nat.one_le_two_pow
  have hpow : 2 ^ m₁ = 2 ^ m₂ := by omega
  exact Nat.pow_right_injective (by norm_num) hpow

/-- Every affine-shift truncated Leavitt algebra `ShiftLeavitt P` has infinite representation type,
witnessed by the family `i ↦ S_{i + 1}` of dimensions `2^{i + 1} - 1`. -/
theorem hasInfiniteRepresentationType : HasInfiniteRepresentationType k (ShiftLeavitt P) := by
  refine ⟨fun i => treeModuleCat P (i + 1),
    fun i => isFiniteDimensional_and_indecomposable_treeModuleCat P (Nat.succ_pos i),
    fun i j hij => ⟨fun e => hij (Nat.succ.inj <|
      (treeModule_nonempty_equiv_iff P).mp ⟨e⟩)⟩⟩

end TreeModuleProps

end TreeModules

/-! ### Section 3: Division-Ring Bimodule Spectral Bounds and Endofinite Socle Annihilation -/

section SpectralAnnihilation

variable {k : Type u} [Field k] (P : ShiftParams k)

/-- A subbimodule of a `(ShiftLeavitt P, D)`-bimodule `V`: a `D`-submodule stable under the left
action of `ShiftLeavitt P`. -/
private def IsASub (P : ShiftParams k) {D V : Type*} [DivisionRing D] [AddCommGroup V]
    [Module (ShiftLeavitt P) V] [Module D V] (W : Submodule D V) : Prop :=
  ∀ (a : ShiftLeavitt P) {w : V}, w ∈ W → a • w ∈ W

private lemma zEigenspace_independent {D V : Type*} [DivisionRing D] [AddCommGroup V]
    [Module (ShiftLeavitt P) V] [Module D V] [SMulCommClass (ShiftLeavitt P) D V]
    (S : Finset ℤ) (v : ℤ → V)
    (hv : ∀ n ∈ S, ShiftLeavitt.z P • v n = algebraMap k (ShiftLeavitt P) (P.σ n) • v n)
    (hsum : ∑ n ∈ S, v n = 0) : ∀ n ∈ S, v n = 0 := by
  classical
  intro n₀ hn₀
  let q : k[X] := ∏ m ∈ S.erase n₀, (Polynomial.X - Polynomial.C (P.σ m))
  have hact : ∀ n ∈ S, Polynomial.aeval (ShiftLeavitt.z P) q • v n =
      algebraMap k (ShiftLeavitt P) (Polynomial.eval (P.σ n) q) • v n := by
    intro n hn
    have hstep : ∀ (T : Finset ℤ),
        Polynomial.aeval (ShiftLeavitt.z P)
            (∏ m ∈ T, (Polynomial.X - Polynomial.C (P.σ m))) • v n =
          algebraMap k (ShiftLeavitt P)
            (∏ m ∈ T, (P.σ n - P.σ m)) • v n := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a T ha ih =>
        rw [Finset.prod_insert ha, map_mul, mul_smul, ih, Finset.prod_insert ha,
          map_sub, aeval_X, aeval_C, sub_smul, ← mul_smul, ← Algebra.commutes, mul_smul,
          hv n hn, ← mul_smul, ← map_mul, ← mul_smul, ← map_mul, ← sub_smul, ← map_sub,
          sub_mul, mul_comm (∏ m ∈ T, (P.σ n - P.σ m)) (P.σ n)]
    rw [hstep (S.erase n₀)]
    congr 2
    simp [q, Polynomial.eval_prod]
  have happ : Polynomial.aeval (ShiftLeavitt.z P) q • (∑ n ∈ S, v n) = 0 := by
    rw [hsum, smul_zero]
  rw [Finset.smul_sum, Finset.sum_congr rfl (fun n hn => hact n hn),
    ← Finset.add_sum_erase _ _ hn₀] at happ
  have herase : ∑ n ∈ S.erase n₀,
      algebraMap k (ShiftLeavitt P) (Polynomial.eval (P.σ n) q) • v n = 0 := by
    refine Finset.sum_eq_zero fun n hn => ?_
    have hev : Polynomial.eval (P.σ n) q = 0 := by
      simp only [q, Polynomial.eval_prod]
      exact Finset.prod_eq_zero hn (by simp)
    simp [hev]
  rw [herase, add_zero] at happ
  have hne : Polynomial.eval (P.σ n₀) q ≠ 0 := by
    simp only [q, Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun m hm => ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact P.σ_sub_ne_zero (Finset.ne_of_mem_erase hm).symm
  have hinv := congrArg (algebraMap k (ShiftLeavitt P) (Polynomial.eval (P.σ n₀) q)⁻¹ • ·) happ
  simpa [← mul_smul, ← map_mul, inv_mul_cancel₀ hne] using hinv

private lemma card_nonzero_zEigenspaces_le {D V : Type*} [DivisionRing D] [AddCommGroup V]
    [Module (ShiftLeavitt P) V] [Module D V] [SMulCommClass (ShiftLeavitt P) D V]
    [FiniteDimensional D V] (S : Finset ℤ)
    (hne : ∀ n ∈ S, ∃ v : V, v ≠ 0 ∧
      ShiftLeavitt.z P • v = algebraMap k (ShiftLeavitt P) (P.σ n) • v) :
    S.card ≤ Module.finrank D V := by
  choose v hv0 hveig using fun (n : S) => hne n.1 n.2
  have hli : LinearIndependent D v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    classical
    let w : ℤ → V := fun n => if h : n ∈ S then g ⟨n, h⟩ • v ⟨n, h⟩ else 0
    have hw_eig : ∀ n ∈ S,
        ShiftLeavitt.z P • w n = algebraMap k (ShiftLeavitt P) (P.σ n) • w n := by
      intro n hn
      simp only [w, dif_pos hn, smul_comm (ShiftLeavitt.z P), hveig ⟨n, hn⟩,
        smul_comm (algebraMap k (ShiftLeavitt P) (P.σ n))]
    have hw_sum : ∑ n ∈ S, w n = 0 := by
      have : ∑ n ∈ S, w n = ∑ i : S, g i • v i := by
        rw [← Finset.sum_attach S]
        exact Finset.sum_congr rfl fun i _ => dif_pos i.2
      rw [this, hg]
    intro i
    have hwi := zEigenspace_independent P (D := D) S w hw_eig hw_sum i.1 i.2
    simp only [w, dif_pos i.2] at hwi
    exact (smul_eq_zero.mp hwi).resolve_right (hv0 i)
  simpa using hli.fintype_card_le_finrank

private lemma simple_bimodule_specPoly_annihilate {D V : Type*} [DivisionRing D] [AddCommGroup V]
    [Module (ShiftLeavitt P) V] [Module D V] [SMulCommClass (ShiftLeavitt P) D V]
    [FiniteDimensional D V] {W : Submodule D V} (hW : IsASub P W)
    (hpos : 0 < Module.finrank D W)
    (hmin : ∀ U : Submodule D V, U ≤ W → IsASub P U → U = ⊥ ∨ U = W) :
    ∀ w ∈ W, ShiftLeavitt.specPoly P (Module.finrank D W) • w = 0 := by
  set s := Module.finrank D W
  -- Step 1: The leaf projection `1 - p₀ q₀` cannot vanish identically on `W` (doubling bound).
  have hleaf_ne : ∃ w ∈ W, ShiftLeavitt.leafIdem P • w ≠ 0 := by
    by_contra hall
    have hall' : ∀ w ∈ W, ShiftLeavitt.leafIdem P • w = 0 :=
      fun w hw => not_not.mp fun hne => hall ⟨w, hw, hne⟩
    have hpq : ∀ (b : Bool) {w : V}, w ∈ W →
        ShiftLeavitt.pGen P b • (ShiftLeavitt.qGen P b • w) = w := by
      intro b w hw
      rw [← mul_smul, ShiftLeavitt.pGen_mul_qGen, if_pos rfl]
      have h0 : (1 - ShiftLeavitt.p₀ P * ShiftLeavitt.q₀ P) • w = 0 := hall' w hw
      rw [sub_smul, one_smul] at h0
      exact (sub_eq_zero.mp h0).symm
    let Q : Bool → (W →ₗ[D] W) := fun b =>
      { toFun := fun x => ⟨ShiftLeavitt.qGen P b • x.1, hW _ x.2⟩
        map_add' := fun x y => Subtype.ext (smul_add _ x.1 y.1)
        map_smul' := fun d x => Subtype.ext (smul_comm _ d x.1) }
    have hinj : ∀ b : Bool, Function.Injective (Q b) := by
      intro b x y hxy
      apply Subtype.ext
      have h1 : ShiftLeavitt.pGen P b • (ShiftLeavitt.qGen P b • x.1) =
          ShiftLeavitt.pGen P b • (ShiftLeavitt.qGen P b • y.1) :=
        congrArg (ShiftLeavitt.pGen P b • ·) (congrArg Subtype.val hxy)
      rwa [hpq b x.2, hpq b y.2] at h1
    have hdisj : Disjoint (LinearMap.range (Q false)) (LinearMap.range (Q true)) := by
      rw [Submodule.disjoint_def]
      rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      have hval : ShiftLeavitt.qGen P true • y.1 = ShiftLeavitt.qGen P false • x.1 :=
        congrArg Subtype.val hy
      have hx0 : x.1 = 0 := by
        have h1 := congrArg (ShiftLeavitt.pGen P false • ·) hval.symm
        rw [hpq false x.2, ← mul_smul, ShiftLeavitt.pGen_mul_qGen, if_neg Bool.false_ne_true,
          zero_smul] at h1
        exact h1
      apply Subtype.ext
      change ShiftLeavitt.qGen P false • x.1 = 0
      rw [hx0, smul_zero]
    have hfr0 : Module.finrank D (LinearMap.range (Q false)) = s :=
      LinearMap.finrank_range_of_inj (hinj false)
    have hfr1 : Module.finrank D (LinearMap.range (Q true)) = s :=
      LinearMap.finrank_range_of_inj (hinj true)
    have hsum_fr := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range (Q false)) (LinearMap.range (Q true))
    rw [hdisj.eq_bot, finrank_bot, add_zero, hfr0, hfr1] at hsum_fr
    have hle := Submodule.finrank_le (LinearMap.range (Q false) ⊔ LinearMap.range (Q true))
    omega
  -- Step 2: The sum of `σ(n)`-eigenspaces of `z` inside `W` is a nonzero subbimodule, hence `W`.
  let eig : ℤ → Submodule D V := fun n =>
    { carrier := { w ∈ W |
        ShiftLeavitt.z P • w = algebraMap k (ShiftLeavitt P) (P.σ n) • w }
      zero_mem' := ⟨W.zero_mem, by simp⟩
      add_mem' := fun {x y} hx hy =>
        ⟨W.add_mem hx.1 hy.1, by rw [smul_add, hx.2, hy.2, smul_add]⟩
      smul_mem' := fun d {x} hx =>
        ⟨W.smul_mem d hx.1, by rw [smul_comm (ShiftLeavitt.z P) d, hx.2, smul_comm _ d]⟩ }
  have heig_q : ∀ (b : Bool) (n : ℤ) {w : V}, w ∈ eig n →
      ShiftLeavitt.qGen P b • w ∈ eig (n + 1) := by
    intro b n w ⟨hwW, hwz⟩
    refine ⟨hW _ hwW, ?_⟩
    have h1 := congrArg (· • w) (ShiftLeavitt.z_sub_mul_qGen P n b)
    simp only [mul_smul, sub_smul, hwz, sub_self, smul_zero] at h1
    exact sub_eq_zero.mp h1
  have heig_p : ∀ (b : Bool) (n : ℤ) {w : V}, w ∈ eig n →
      ShiftLeavitt.pGen P b • w ∈ eig (n - 1) := by
    intro b n w ⟨hwW, hwz⟩
    refine ⟨hW _ hwW, ?_⟩
    have h1 := congrArg (· • w) (ShiftLeavitt.z_sub_mul_pGen P n b)
    simp only [mul_smul, sub_smul, hwz, sub_self, smul_zero] at h1
    exact sub_eq_zero.mp h1
  let U : Submodule D V := iSup eig
  have hUW : U ≤ W := iSup_le fun n _ hx => hx.1
  have hU_sub : IsASub P U := by
    intro a w hw
    refine ShiftLeavitt.smul_mem_of_generators (P := P) (S := (U : Set V))
      U.zero_mem (fun hx hy => U.add_mem hx hy)
      (fun c {x} hx => ?_) (fun {x} hx => ?_) (fun {x} hx => ?_)
      (fun {x} hx => ?_) (fun {x} hx => ?_) (fun {x} hx => ?_) a hw
    · refine Submodule.iSup_induction eig (motive := fun y =>
          algebraMap k (ShiftLeavitt P) c • y ∈ U) hx (fun n y hy => ?_) (by simp)
        (fun _ _ h₁ h₂ => by rw [smul_add]; exact U.add_mem h₁ h₂)
      refine Submodule.mem_iSup_of_mem n ⟨hW _ hy.1, ?_⟩
      rw [← mul_smul, ← Algebra.commutes, mul_smul, hy.2, ← mul_smul, ← Algebra.commutes, mul_smul]
    · exact Submodule.iSup_induction eig (motive := fun y => ShiftLeavitt.q₀ P • y ∈ U) hx
        (fun n y hy => Submodule.mem_iSup_of_mem (n + 1) (heig_q false n hy)) (by simp)
        (fun _ _ h₁ h₂ => by rw [smul_add]; exact U.add_mem h₁ h₂)
    · exact Submodule.iSup_induction eig (motive := fun y => ShiftLeavitt.q₁ P • y ∈ U) hx
        (fun n y hy => Submodule.mem_iSup_of_mem (n + 1) (heig_q true n hy)) (by simp)
        (fun _ _ h₁ h₂ => by rw [smul_add]; exact U.add_mem h₁ h₂)
    · exact Submodule.iSup_induction eig (motive := fun y => ShiftLeavitt.p₀ P • y ∈ U) hx
        (fun n y hy => Submodule.mem_iSup_of_mem (n - 1) (heig_p false n hy)) (by simp)
        (fun _ _ h₁ h₂ => by rw [smul_add]; exact U.add_mem h₁ h₂)
    · exact Submodule.iSup_induction eig (motive := fun y => ShiftLeavitt.p₁ P • y ∈ U) hx
        (fun n y hy => Submodule.mem_iSup_of_mem (n - 1) (heig_p true n hy)) (by simp)
        (fun _ _ h₁ h₂ => by rw [smul_add]; exact U.add_mem h₁ h₂)
    · refine Submodule.iSup_induction eig (motive := fun y => ShiftLeavitt.z P • y ∈ U) hx
        (fun n y hy => Submodule.mem_iSup_of_mem n ⟨hW _ hy.1, ?_⟩) (by simp)
        (fun _ _ h₁ h₂ => by rw [smul_add]; exact U.add_mem h₁ h₂)
      rw [hy.2, ← mul_smul, ← Algebra.commutes, mul_smul, hy.2]
  have hU_ne : U ≠ ⊥ := by
    obtain ⟨w, hwW, hwl⟩ := hleaf_ne
    have hmem : ShiftLeavitt.leafIdem P • w ∈ eig 0 := by
      refine ⟨hW _ hwW, ?_⟩
      have h0 := congrArg (· • w) (ShiftLeavitt.z_sub_σ0_mul_leafIdem P)
      simp only [mul_smul, sub_smul, zero_smul] at h0
      exact sub_eq_zero.mp h0
    intro hbot
    have : ShiftLeavitt.leafIdem P • w ∈ (⊥ : Submodule D V) :=
      hbot ▸ Submodule.mem_iSup_of_mem (0 : ℤ) hmem
    exact hwl ((Submodule.mem_bot _).mp this)
  have hUW_eq : U = W := (hmin U hUW hU_sub).resolve_left hU_ne
  -- Step 3: Nonzero heights propagate upward via `q₀`, bounding `n ∈ {-(s - 1), ..., 0}`.
  have hshift_up : ∀ {n : ℤ}, n ≠ 0 → (eig n ≠ ⊥) → eig (n + 1) ≠ ⊥ := by
    intro n hn hne
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hlw : ShiftLeavitt.leafIdem P • w = 0 := by
      have h1 := congrArg (· • w) (ShiftLeavitt.leafIdem_mul_z_sub_σ0 P)
      rw [mul_smul, sub_smul, hw.2, ← sub_smul, ← map_sub, ← mul_smul, ← Algebra.commutes,
        mul_smul, zero_smul] at h1
      have hne' : P.σ n - P.σ 0 ≠ 0 := P.σ_sub_ne_zero hn
      have h2 := congrArg (algebraMap k (ShiftLeavitt P) (P.σ n - P.σ 0)⁻¹ • ·) h1
      rw [← mul_smul, ← map_mul, inv_mul_cancel₀ hne', map_one, one_smul, smul_zero] at h2
      exact h2
    have hpq : ShiftLeavitt.p₀ P • (ShiftLeavitt.q₀ P • w) = w := by
      dsimp [ShiftLeavitt.leafIdem] at hlw
      rw [sub_smul, one_smul, mul_smul] at hlw
      exact (sub_eq_zero.mp hlw).symm
    have hqw0 : ShiftLeavitt.q₀ P • w ≠ 0 := fun h0 => hw0 (by rw [← hpq, h0, smul_zero])
    intro hbot
    exact hqw0 ((Submodule.mem_bot _).mp (hbot ▸ heig_q false n hw))
  have hcard_bound : ∀ S : Finset ℤ, (∀ n ∈ S, eig n ≠ ⊥) → S.card ≤ s := by
    intro S hS
    let : Module (ShiftLeavitt P) W :=
      { smul := fun a x => ⟨a • x.1, hW a x.2⟩
        one_smul := fun x => Subtype.ext (one_smul _ x.1)
        mul_smul := fun a b x => Subtype.ext (mul_smul a b x.1)
        smul_zero := fun a => Subtype.ext (smul_zero a)
        smul_add := fun a x y => Subtype.ext (smul_add a x.1 y.1)
        add_smul := fun a b x => Subtype.ext (add_smul a b x.1)
        zero_smul := fun x => Subtype.ext (zero_smul _ x.1) }
    have : SMulCommClass (ShiftLeavitt P) D W :=
      ⟨fun a d x => Subtype.ext (smul_comm a d x.1)⟩
    refine card_nonzero_zEigenspaces_le P (V := W) S fun n hn => ?_
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hS n hn)
    exact ⟨⟨w, hw.1⟩, fun h => hw0 (congrArg Subtype.val h), Subtype.ext hw.2⟩
  have heig_bot : ∀ n : ℤ, (0 < n ∨ n ≤ -(s : ℤ)) → eig n = ⊥ := by
    intro n hn
    by_contra hne
    rcases hn with hpos_n | hneg_n
    · have hall : ∀ t : ℕ, eig (n + (t : ℤ)) ≠ ⊥ := by
        intro t
        induction t with
        | zero => simpa using hne
        | succ t ih =>
          have : n + ((t + 1 : ℕ) : ℤ) = (n + (t : ℤ)) + 1 := by push_cast; ring
          rw [this]
          exact hshift_up (by omega) ih
      let S : Finset ℤ := (Finset.range (s + 1)).image (fun t : ℕ => n + (t : ℤ))
      have hcard : S.card = s + 1 := by
        rw [Finset.card_image_of_injective _ (fun a b hab => by omega), Finset.card_range]
      have hle := hcard_bound S fun m hm => by
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hm
        exact hall t
      omega
    · have hall : ∀ t : ℕ, t ≤ s → eig (n + (t : ℤ)) ≠ ⊥ := by
        intro t ht
        induction t with
        | zero => simpa using hne
        | succ t ih =>
          have : n + ((t + 1 : ℕ) : ℤ) = (n + (t : ℤ)) + 1 := by push_cast; ring
          rw [this]
          exact hshift_up (by omega) (ih (by omega))
      let S : Finset ℤ := (Finset.range (s + 1)).image (fun t : ℕ => n + (t : ℤ))
      have hcard : S.card = s + 1 := by
        rw [Finset.card_image_of_injective _ (fun a b hab => by omega), Finset.card_range]
      have hle := hcard_bound S fun m hm => by
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hm
        exact hall t (Nat.le_of_lt_succ (Finset.mem_range.mp ht))
      omega
  -- Step 4: `specPoly P s` kills `eig (-j)` for every `0 ≤ j < s`, hence kills all of `W = U`.
  intro w hwW
  rw [← hUW_eq] at hwW
  refine Submodule.iSup_induction eig (motive := fun y => ShiftLeavitt.specPoly P s • y = 0) hwW
    (fun n y hy => ?_) (smul_zero _) (fun _ _ h₁ h₂ => by rw [smul_add, h₁, h₂, add_zero])
  by_cases hrange : -(s : ℤ) < n ∧ n ≤ 0
  · let j : ℕ := (-n).toNat
    have hj : j < s := by omega
    have hn_eq : n = -(j : ℤ) := by omega
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem
      (fun i : ℕ => Polynomial.X - Polynomial.C (P.σ (-(i : ℤ)))) (Finset.mem_range.mpr hj)
    have hsp : ShiftLeavitt.specPoly P s =
        Polynomial.aeval (ShiftLeavitt.z P) q *
          (ShiftLeavitt.z P - algebraMap k (ShiftLeavitt P) (P.σ (-(j : ℤ)))) := by
      change Polynomial.aeval (ShiftLeavitt.z P) (ShiftLeavitt.specPolynomial P s) = _
      have hq' : ShiftLeavitt.specPolynomial P s =
          q * (Polynomial.X - Polynomial.C (P.σ (-(j : ℤ)))) := by rw [mul_comm]; exact hq
      rw [hq', _root_.map_mul, map_sub, aeval_X, aeval_C]
    rw [hsp, mul_smul, sub_smul, ← hn_eq, hy.2, sub_self, smul_zero]
  · have hbot : eig n = ⊥ := heig_bot n (by omega)
    have hy0 : y = 0 := (Submodule.mem_bot D).mp (hbot ▸ hy)
    rw [hy0, smul_zero]

/-- Spectral annihilation for finite-dimensional `(ShiftLeavitt P, D)`-bimodules over any division
ring `D`: if `r = finrank_D V`, then `P_{max r 1}(z)^{max r 1}` annihilates `V`. -/
theorem specPoly_pow_annihilate_of_divisionRing {D : Type*} [DivisionRing D]
    {V : Type*} [AddCommGroup V] [Module (ShiftLeavitt P) V] [Module D V]
    [SMulCommClass (ShiftLeavitt P) D V] [FiniteDimensional D V] (v : V) :
    ShiftLeavitt.specPoly P (max (Module.finrank D V) 1) ^
        (max (Module.finrank D V) 1) • v = 0 := by
  suffices h : ∀ (r : ℕ) (V : Type _) [AddCommGroup V] [Module (ShiftLeavitt P) V]
      [Module D V] [SMulCommClass (ShiftLeavitt P) D V] [FiniteDimensional D V],
      Module.finrank D V = r →
      ∀ v : V, ShiftLeavitt.specPoly P (max r 1) ^ (max r 1) • v = 0 from
    h (Module.finrank D V) V rfl v
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro V _ _ _ _ _ hr v
    by_cases hr0 : r = 0
    · have hsub : Subsingleton V := Module.finrank_zero_iff.mp (hr.trans hr0)
      rw [hsub.elim v 0, smul_zero]
    · have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
      let pred : ℕ → Prop := fun s =>
        0 < s ∧ ∃ W : Submodule D V, IsASub P W ∧ Module.finrank D W = s
      have hex : ∃ s, pred s :=
        ⟨r, hrpos, ⊤, fun _ _ _ => Submodule.mem_top, (finrank_top D V).trans hr⟩
      classical
      let s := Nat.find hex
      obtain ⟨hs_pos, W, hW_sub, hW_fr⟩ := Nat.find_spec hex
      have hs_le : s ≤ r := by have := Submodule.finrank_le W; omega
      have hmin : ∀ U : Submodule D V, U ≤ W → IsASub P U → U = ⊥ ∨ U = W := by
        intro U hUW hU_sub
        by_cases hU0 : Module.finrank D U = 0
        · left; exact Submodule.finrank_eq_zero.mp hU0
        · right
          have hge : s ≤ Module.finrank D U :=
            Nat.find_min' hex ⟨Nat.pos_of_ne_zero hU0, U, hU_sub, rfl⟩
          exact Submodule.eq_of_le_of_finrank_eq hUW (by have := Submodule.finrank_mono hUW; omega)
      have hkillW : ∀ w ∈ W, ShiftLeavitt.specPoly P s • w = 0 := by
        have hW_fr' : Module.finrank D W = s := hW_fr
        rw [← hW_fr']
        exact simple_bimodule_specPoly_annihilate P hW_sub (by omega) hmin
      -- Pass to the quotient `(ShiftLeavitt P, D)`-bimodule `V ⧸ W` of `D`-finrank `r - s < r`.
      let smulQ : ShiftLeavitt P → V ⧸ W → V ⧸ W := fun a =>
        Quotient.lift (fun x => Submodule.Quotient.mk (a • x)) fun x y hxy => by
          apply (Submodule.Quotient.eq W).mpr
          rw [← smul_sub]
          exact hW_sub a ((Submodule.Quotient.eq W).mp (Quotient.sound hxy))
      let : Module (ShiftLeavitt P) (V ⧸ W) :=
        { smul := smulQ
          one_smul := fun q => Quotient.inductionOn' q fun x =>
            congrArg Submodule.Quotient.mk (one_smul _ x)
          mul_smul := fun a b q => Quotient.inductionOn' q fun x =>
            congrArg Submodule.Quotient.mk (mul_smul a b x)
          smul_zero := fun a => congrArg Submodule.Quotient.mk (smul_zero a)
          smul_add := fun a q₁ q₂ => Quotient.inductionOn₂' q₁ q₂ fun x y =>
            congrArg Submodule.Quotient.mk (smul_add a x y)
          add_smul := fun a b q => Quotient.inductionOn' q fun x =>
            congrArg Submodule.Quotient.mk (add_smul a b x)
          zero_smul := fun q => Quotient.inductionOn' q fun x =>
            congrArg Submodule.Quotient.mk (zero_smul _ x) }
      have : SMulCommClass (ShiftLeavitt P) D (V ⧸ W) :=
        ⟨fun a d q => Quotient.inductionOn' q fun x =>
          congrArg Submodule.Quotient.mk (smul_comm a d x)⟩
      have hfrQ : Module.finrank D (V ⧸ W) = r - s := by
        have hadd := Submodule.finrank_quotient_add_finrank W
        rw [hW_fr, hr] at hadd
        omega
      by_cases hsr : s = r
      · have hWtop : W = ⊤ := Submodule.eq_top_of_finrank_eq (hW_fr.trans (hsr.trans hr.symm))
        have h1 : ShiftLeavitt.specPoly P s ^ 1 • v = 0 := by
          rw [pow_one]; exact hkillW v (hWtop ▸ Submodule.mem_top)
        exact ShiftLeavitt.specPoly_pow_smul_eq_zero_of_le P (by omega) (by omega) h1
      · have hlt : r - s < r := by omega
        have hpos_rs : 1 ≤ r - s := by omega
        have hq0 := ih (r - s) hlt (V ⧸ W) hfrQ (Submodule.Quotient.mk v)
        have hmem : ShiftLeavitt.specPoly P (max (r - s) 1) ^ (max (r - s) 1) • v ∈ W :=
          (Submodule.Quotient.mk_eq_zero W).mp hq0
        have hmem' : ShiftLeavitt.specPoly P r ^ (r - s) • v ∈ W := by
          simpa [Nat.max_eq_left hpos_rs] using
            (show ShiftLeavitt.specPoly P r ^ (r - s) • v ∈ W from by
              have hq1 : ShiftLeavitt.specPoly P r ^ (r - s) • (Submodule.Quotient.mk v : V ⧸ W) =
                  0 := ShiftLeavitt.specPoly_pow_smul_eq_zero_of_le P (by omega) (by omega) hq0
              exact (Submodule.Quotient.mk_eq_zero W).mp hq1)
        have hw1 : ShiftLeavitt.specPoly P s ^ 1 •
            (ShiftLeavitt.specPoly P r ^ (r - s) • v) = 0 := by
          rw [pow_one]; exact hkillW _ hmem'
        have hw2 : ShiftLeavitt.specPoly P r ^ 1 •
            (ShiftLeavitt.specPoly P r ^ (r - s) • v) = 0 :=
          ShiftLeavitt.specPoly_pow_smul_eq_zero_of_le P hs_le le_rfl hw1
        rw [← mul_smul, ← pow_add] at hw2
        have hmax : max r 1 = r := Nat.max_eq_left hrpos
        rw [hmax]
        exact ShiftLeavitt.specPoly_pow_smul_eq_zero_of_le P le_rfl (by omega) hw2

/-! #### Schur `Hom`-space dimension bound and ascending `E`-socle induction -/

private lemma strict_chain_length_le_compositionSeries {α : Type*} [Lattice α] [BoundedOrder α]
    [IsModularLattice α] (cs : CompositionSeries α) (hhead : cs.head = ⊥) (hlast : cs.last = ⊤)
    {r : ℕ} (W : Fin (r + 1) → α) (hstrict : StrictMono W) :
    r ≤ cs.length := by
  let proj : Fin r → Fin (cs.length + 1) → α := fun j i =>
    W j.castSucc ⊔ (W j.succ ⊓ cs i)
  have hex : ∀ j : Fin r, ∃ i : Fin cs.length, proj j i.castSucc < proj j i.succ := by
    intro j
    by_contra hall
    have hall' : ∀ i : Fin cs.length, ¬ proj j i.castSucc < proj j i.succ :=
      fun i hi => hall ⟨i, hi⟩
    have hle_step : ∀ i : Fin cs.length, proj j i.succ ≤ proj j i.castSucc := by
      intro i
      have hmono : proj j i.castSucc ≤ proj j i.succ :=
        sup_le_sup_left (inf_le_inf_left _ (cs.step i).le) _
      exact le_of_eq (eq_of_le_of_not_lt hmono (hall' i)).symm
    have hle_all : ∀ (t : ℕ) (ht : t ≤ cs.length), proj j ⟨t, Nat.lt_succ_of_le ht⟩ ≤ proj j 0 := by
      intro t ht
      induction t with
      | zero => exact le_rfl
      | succ t ih =>
        exact (hle_step ⟨t, ht⟩).trans (ih (Nat.le_of_succ_le ht))
    have h0 : proj j 0 = W j.castSucc := by
      change W j.castSucc ⊔ (W j.succ ⊓ cs.head) = W j.castSucc
      simp [hhead]
    have hL : proj j (Fin.last cs.length) = W j.succ := by
      change W j.castSucc ⊔ (W j.succ ⊓ cs.last) = W j.succ
      rw [hlast, inf_top_eq, sup_eq_right]
      exact le_of_lt (hstrict (Fin.castSucc_lt_succ))
    have hcontra : W j.succ ≤ W j.castSucc := by
      rw [← hL, ← h0]
      exact hle_all cs.length le_rfl
    exact not_lt_of_ge hcontra (hstrict (Fin.castSucc_lt_succ))
  choose idx hidx using hex
  have hinj : Function.Injective idx := by
    intro j₁ j₂ heq
    by_contra hne
    wlog hlt : j₁ < j₂ generalizing j₁ j₂
    · exact this heq.symm (Ne.symm hne) ((lt_or_gt_of_ne hne).resolve_left hlt)
    set i := idx j₁
    have hcov : cs i.castSucc ⋖ cs i.succ := cs.step i
    set a := cs i.castSucc
    set b := cs i.succ
    have hWle : W j₁.succ ≤ W j₂.castSucc := by
      have : j₁.succ ≤ j₂.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
      exact hstrict.monotone this
    have hc1_ne : a ⊔ (W j₁.succ ⊓ b) ≠ a := by
      intro hca
      have hsub : W j₁.succ ⊓ b ≤ a := le_sup_right.trans hca.le
      have hba : W j₁.succ ⊓ b ≤ W j₁.succ ⊓ a := le_inf inf_le_left hsub
      have hp : proj j₁ i.succ ≤ proj j₁ i.castSucc := sup_le_sup_left hba _
      exact not_lt_of_ge hp (hidx j₁)
    have hc1_lt : a < a ⊔ (W j₁.succ ⊓ b) := lt_of_le_of_ne le_sup_left hc1_ne.symm
    have hc1_le : a ⊔ (W j₁.succ ⊓ b) ≤ b := sup_le hcov.le inf_le_right
    have hc1_eq : a ⊔ (W j₁.succ ⊓ b) = b :=
      eq_of_le_of_not_lt hc1_le fun hltb => hcov.2 hc1_lt hltb
    have hc2_eq : (W j₂.castSucc ⊓ b) ⊔ a = b := by
      rw [sup_comm]
      refine le_antisymm (sup_le hcov.le inf_le_right) ?_
      calc b = a ⊔ (W j₁.succ ⊓ b) := hc1_eq.symm
        _ ≤ a ⊔ (W j₂.castSucc ⊓ b) := sup_le_sup_left (inf_le_inf_right b hWle) a
    have hmod_le : W j₂.castSucc ⊓ b ≤ W j₂.succ :=
      inf_le_left.trans (le_of_lt (hstrict (Fin.castSucc_lt_succ)))
    have hmeet : W j₂.succ ⊓ b = (W j₂.castSucc ⊓ b) ⊔ (W j₂.succ ⊓ a) := by
      conv_lhs => rw [← hc2_eq, inf_comm]
      rw [sup_inf_assoc_of_le a hmod_le, inf_comm a (W j₂.succ)]
    have hproj_le : proj j₂ i.succ ≤ proj j₂ i.castSucc := by
      change W j₂.castSucc ⊔ (W j₂.succ ⊓ b) ≤ W j₂.castSucc ⊔ (W j₂.succ ⊓ a)
      rw [hmeet]
      exact sup_le le_sup_left (sup_le (inf_le_left.trans le_sup_left) le_sup_right)
    have hidx2 : proj j₂ i.castSucc < proj j₂ i.succ := heq ▸ hidx j₂
    exact not_lt_of_ge hproj_le hidx2
  simpa using Fintype.card_le_of_injective idx hinj

/-- Right `End_E(S)`-module (that is, left `(End_E(S))ᵐᵒᵖ`-module) structure on `S →ₗ[E] M` by
precomposition `(op d • f)(x) = f(d x)`. -/
@[instance_reducible]
private def homEndMopModule {E S M : Type*} [Ring E] [AddCommGroup S] [Module E S]
    [AddCommGroup M] [Module E M] : Module (Module.End E S)ᵐᵒᵖ (S →ₗ[E] M) where
  smul d f := f.comp d.unop
  one_smul _ := LinearMap.ext fun _ => rfl
  mul_smul _ _ _ := LinearMap.ext fun _ => rfl
  smul_zero _ := LinearMap.ext fun _ => rfl
  smul_add _ _ _ := LinearMap.ext fun _ => rfl
  add_smul d₁ d₂ f := LinearMap.ext fun x => map_add f (d₁.unop x) (d₂.unop x)
  zero_smul f := LinearMap.ext fun _ => map_zero f

/-- Schur injectivity lemma: if `S` is a simple left `E`-module and `f₁, ..., f_r : S →ₗ[E] M` are
linearly independent over the division ring `(End_E(S))ᵐᵒᵖ`, then the induced direct-sum map
`(Fin r → S) →ₗ[E] M` is injective. -/
private lemma directSum_injective_of_hom_linearIndependent {E S M : Type*} [Ring E]
    [AddCommGroup S] [Module E S] [IsSimpleModule E S] [AddCommGroup M] [Module E M] :
    ∀ {r : ℕ} (f : Fin r → (S →ₗ[E] M)),
      @LinearIndependent (Fin r) (Module.End E S)ᵐᵒᵖ (S →ₗ[E] M) f _ _
        (homEndMopModule (E := E) (S := S) (M := M)) →
      Function.Injective (fun u : Fin r → S => ∑ i : Fin r, f i (u i)) := by
  let : Module (Module.End E S)ᵐᵒᵖ (S →ₗ[E] M) := homEndMopModule
  classical
  let : DivisionRing (Module.End E S) := inferInstance
  intro r
  induction r with
  | zero =>
    intro _ _ u₁ u₂ _
    funext i; exact Fin.elim0 i
  | succ r ih =>
    intro f hli
    have hli_init : LinearIndependent (Module.End E S)ᵐᵒᵖ (fun i : Fin r => f i.castSucc) :=
      hli.comp Fin.castSucc (Fin.castSucc_injective r)
    have hinj_init := ih (fun i : Fin r => f i.castSucc) hli_init
    let Φ : (Fin r → S) →ₗ[E] M :=
      { toFun := fun u => ∑ i : Fin r, f i.castSucc (u i)
        map_add' := fun u v => by simp [Finset.sum_add_distrib]
        map_smul' := fun e u => by simp [Finset.smul_sum] }
    let K : Submodule E S := (LinearMap.range Φ).comap (f (Fin.last r))
    rcases eq_bot_or_eq_top K with hKbot | hKtop
    · intro u₁ u₂ hsum
      have hdiff : ∑ i : Fin (r + 1), f i ((u₁ - u₂) i) = 0 := by
        have : (∑ i, f i (u₁ i)) - (∑ i, f i (u₂ i)) = 0 := sub_eq_zero.mpr hsum
        simpa [← Finset.sum_sub_distrib, map_sub] using this
      rw [Fin.sum_univ_castSucc] at hdiff
      have hmem : (u₁ - u₂) (Fin.last r) ∈ K := by
        refine ⟨fun i => -((u₁ - u₂) i.castSucc), ?_⟩
        change ∑ i : Fin r, f i.castSucc (-((u₁ - u₂) i.castSucc)) =
          f (Fin.last r) ((u₁ - u₂) (Fin.last r))
        simp only [map_neg, Finset.sum_neg_distrib]
        exact neg_eq_iff_add_eq_zero.mpr hdiff
      have hlast : (u₁ - u₂) (Fin.last r) = 0 := (Submodule.mem_bot _).mp (hKbot ▸ hmem)
      rw [hlast, map_zero, add_zero] at hdiff
      have hinit : (fun i : Fin r => (u₁ - u₂) i.castSucc) = 0 :=
        hinj_init (by simpa using hdiff)
      funext i
      refine Fin.lastCases ?_ ?_ i
      · exact sub_eq_zero.mp hlast
      · intro j; exact sub_eq_zero.mp (congrFun hinit j)
    · exfalso
      have hex : ∀ x : S, ∃ u : Fin r → S, Φ u = f (Fin.last r) x := fun x =>
        show x ∈ K from hKtop ▸ Submodule.mem_top
      choose g hg using hex
      have hg_add : ∀ x y : S, g (x + y) = g x + g y := fun x y =>
        hinj_init (show Φ (g (x + y)) = Φ (g x + g y) by rw [map_add, hg, hg, hg, map_add])
      have hg_smul : ∀ (e : E) (x : S), g (e • x) = e • g x := fun e x =>
        hinj_init (show Φ (g (e • x)) = Φ (e • g x) by rw [map_smul, hg, hg, map_smul])
      let d : Fin r → Module.End E S := fun i =>
        { toFun := fun x => g x i
          map_add' := fun x y => congrFun (hg_add x y) i
          map_smul' := fun e x => congrFun (hg_smul e x) i }
      let coef : Fin (r + 1) → (Module.End E S)ᵐᵒᵖ :=
        Fin.lastCases (-1 : (Module.End E S)ᵐᵒᵖ) (fun j => MulOpposite.op (d j))
      have hrel : ∑ i : Fin (r + 1), coef i • f i = 0 := by
        dsimp only [coef]
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc, neg_one_smul]
        ext x
        have hgx : (∑ i : Fin r, f i.castSucc (d i x)) = f (Fin.last r) x := hg x
        rw [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.zero_apply]
        have hsum : (∑ i : Fin r, (MulOpposite.op (d i) • f i.castSucc) x) =
            ∑ i : Fin r, f i.castSucc (d i x) := rfl
        rw [hsum, hgx, add_neg_cancel]
      have hcoef := Fintype.linearIndependent_iff.mp hli coef hrel (Fin.last r)
      simp only [coef, Fin.lastCases_last] at hcoef
      exact one_ne_zero (neg_eq_zero.mp hcoef)

private lemma hom_simple_card_bound {E S M : Type*} [Ring E]
    [AddCommGroup S] [Module E S] [IsSimpleModule E S] [AddCommGroup M] [Module E M]
    (cs : CompositionSeries (Submodule E M)) (hhead : cs.head = ⊥) (hlast : cs.last = ⊤)
    {r : ℕ} (f : Fin r → (S →ₗ[E] M))
    (hli : @LinearIndependent (Fin r) (Module.End E S)ᵐᵒᵖ (S →ₗ[E] M) f _ _
      (homEndMopModule (E := E) (S := S) (M := M))) :
    r ≤ cs.length := by
  have hinj := directSum_injective_of_hom_linearIndependent f hli
  have : Nontrivial S := IsSimpleModule.nontrivial E S
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : S)
  let : Module (Module.End E S)ᵐᵒᵖ (S →ₗ[E] M) := homEndMopModule
  let W : Fin (r + 1) → Submodule E M := fun j =>
    ⨆ (i : Fin r) (_ : i.1 < j.1), LinearMap.range (f i)
  have hstrict : StrictMono W := by
    refine Fin.strictMono_iff_lt_succ.mpr fun j => ?_
    have hle : W j.castSucc ≤ W j.succ :=
      iSup₂_mono' fun i hi => ⟨i, Nat.lt_succ_of_lt hi, le_rfl⟩
    refine lt_of_le_of_ne hle fun heq => ?_
    have hmem : f j x₀ ∈ W j.succ :=
      Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem (Nat.lt_succ_self j.1) ⟨x₀, rfl⟩)
    rw [← heq] at hmem
    have hex_u : ∀ y ∈ W j.castSucc, ∃ u : Fin r → S,
        (∀ i : Fin r, j.1 ≤ i.1 → u i = 0) ∧ ∑ i : Fin r, f i (u i) = y := by
      intro y hy
      refine Submodule.iSup_induction (fun i : Fin r => ⨆ (_ : i.1 < j.1), LinearMap.range (f i))
        (motive := fun z => ∃ u : Fin r → S,
          (∀ i : Fin r, j.1 ≤ i.1 → u i = 0) ∧ ∑ i : Fin r, f i (u i) = z)
        hy (fun i z hz => ?_) ⟨0, fun _ _ => rfl, by simp⟩ ?_
      · by_cases hij : i.1 < j.1
        · simp only [hij, iSup_pos] at hz
          obtain ⟨s, rfl⟩ := hz
          classical
          refine ⟨Pi.single (M := fun _ : Fin r => S) i s, fun t ht =>
            Pi.single_eq_of_ne (M := fun _ : Fin r => S) (fun h : t = i => by subst h; omega) s,
            ?_⟩
          refine (Finset.sum_eq_single i (fun x _ hxi => ?_)
            (fun h => absurd (Finset.mem_univ i) h)).trans ?_
          · rw [Pi.single_eq_of_ne (M := fun _ : Fin r => S) hxi, map_zero]
          · rw [Pi.single_eq_same (M := fun _ : Fin r => S)]
        · simp only [hij, iSup_neg, not_false_eq_true, Submodule.mem_bot] at hz
          exact ⟨0, fun _ _ => rfl, by simp [hz]⟩
      · rintro z₁ z₂ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, rfl⟩
        exact ⟨u₁ + u₂, fun i hi => by simp [hu₁ i hi, hu₂ i hi],
          by simp [Finset.sum_add_distrib]⟩
    obtain ⟨u, hu_zero, hu_sum⟩ := hex_u (f j x₀) hmem
    classical
    let u₀ : Fin r → S := fun i => if i = j then x₀ else 0
    have heq_sum : (∑ i : Fin r, f i (u i)) = ∑ i : Fin r, f i (u₀ i) := by
      rw [hu_sum]
      symm
      refine (Finset.sum_eq_single j (fun i _ hij => ?_)
        (fun h => absurd (Finset.mem_univ j) h)).trans ?_
      · simp only [u₀, if_neg hij, map_zero]
      · simp only [u₀, ↓reduceIte]
    have hu_eq := congrFun (hinj heq_sum) j
    rw [hu_zero j le_rfl] at hu_eq
    simp only [u₀, ↓reduceIte] at hu_eq
    exact hx₀ hu_eq.symm
  exact strict_chain_length_le_compositionSeries cs hhead hlast W hstrict

private lemma hom_simple_specPoly_annihilate {E S M : Type*} [Ring E]
    [AddCommGroup S] [Module E S] [IsSimpleModule E S]
    [AddCommGroup M] [Module (ShiftLeavitt P) M] [Module E M]
    [SMulCommClass (ShiftLeavitt P) E M]
    (cs : CompositionSeries (Submodule E M)) (hhead : cs.head = ⊥) (hlast : cs.last = ⊤)
    (f : S →ₗ[E] M) :
    ∀ x : S,
      ShiftLeavitt.specPoly P (max cs.length 1) ^ (max cs.length 1) • f x = 0 := by
  classical
  let : DivisionRing (Module.End E S) := inferInstance
  let : Module (Module.End E S)ᵐᵒᵖ (S →ₗ[E] M) := homEndMopModule
  let smulA : ShiftLeavitt P → (S →ₗ[E] M) → (S →ₗ[E] M) := fun a g =>
    { toFun := fun x => a • g x
      map_add' := fun x y => by rw [map_add, smul_add]
      map_smul' := fun e x => by dsimp; rw [map_smul, smul_comm a e] }
  let : Module (ShiftLeavitt P) (S →ₗ[E] M) :=
    { smul := smulA
      one_smul := fun g => LinearMap.ext fun x => one_smul _ (g x)
      mul_smul := fun a b g => LinearMap.ext fun x => mul_smul a b (g x)
      smul_zero := fun a => LinearMap.ext fun _ => smul_zero a
      smul_add := fun a g₁ g₂ => LinearMap.ext fun x => smul_add a (g₁ x) (g₂ x)
      add_smul := fun a b g => LinearMap.ext fun x => add_smul a b (g x)
      zero_smul := fun g => LinearMap.ext fun x => zero_smul _ (g x) }
  have : SMulCommClass (ShiftLeavitt P) (Module.End E S)ᵐᵒᵖ (S →ₗ[E] M) :=
    ⟨fun a d g => LinearMap.ext fun x => by
      have h1 : (a • (d • g)) x = a • g (d.unop x) := rfl
      have h2 : (d • (a • g)) x = a • g (d.unop x) := rfl
      exact h1.trans h2.symm⟩
  have : FiniteDimensional (Module.End E S)ᵐᵒᵖ (S →ₗ[E] M) := by
    -- Build a maximal linearly independent family of size `r ≤ cs.length`; it spans `S →ₗ[E] M`.
    have hstep : ∀ d : ℕ, d ≤ cs.length + 1 →
        ∀ (g : Fin (cs.length + 1 - d) → (S →ₗ[E] M)),
          LinearIndependent (Module.End E S)ᵐᵒᵖ g →
          FiniteDimensional (Module.End E S)ᵐᵒᵖ (S →ₗ[E] M) := by
      intro d
      induction d with
      | zero =>
        intro _ g hg
        exact absurd (hom_simple_card_bound cs hhead hlast g hg) (by omega)
      | succ d ih =>
        intro hd g hg
        let r := cs.length + 1 - (d + 1)
        by_cases hspan : Submodule.span (Module.End E S)ᵐᵒᵖ (Set.range g) = ⊤
        · exact Module.Finite.of_basis (Module.Basis.mk hg (by rw [hspan]))
        · have hex : ∃ h : S →ₗ[E] M,
              h ∉ Submodule.span (Module.End E S)ᵐᵒᵖ (Set.range g) := by
            by_contra hall
            exact hspan (eq_top_iff.mpr fun h _ => not_not.mp fun hn => hall ⟨h, hn⟩)
          obtain ⟨h, hh⟩ := hex
          have hr_eq : r + 1 = cs.length + 1 - d := by omega
          let g' : Fin (r + 1) → (S →ₗ[E] M) := Fin.cons h g
          have hg' : LinearIndependent (Module.End E S)ᵐᵒᵖ g' :=
            linearIndependent_finCons.mpr ⟨hg, hh⟩
          exact ih (by omega) (g' ∘ Fin.cast hr_eq.symm)
            (hg'.comp _ (Fin.cast_injective hr_eq.symm))
    exact hstep (cs.length + 1) le_rfl (fun i => Fin.elim0 (i.cast (Nat.sub_self _)))
      (Fintype.linearIndependent_iff.mpr fun _ _ i => Fin.elim0 (i.cast (Nat.sub_self _)))
  have hfr_le : Module.finrank (Module.End E S)ᵐᵒᵖ (S →ₗ[E] M) ≤ cs.length := by
    let b := Module.finBasis (Module.End E S)ᵐᵒᵖ (S →ₗ[E] M)
    exact hom_simple_card_bound cs hhead hlast b b.linearIndependent
  have hkill := specPoly_pow_annihilate_of_divisionRing P
    (D := (Module.End E S)ᵐᵒᵖ) (V := S →ₗ[E] M) f
  have hkill' :
      ShiftLeavitt.specPoly P (max cs.length 1) ^ (max cs.length 1) • f = 0 :=
    ShiftLeavitt.specPoly_pow_smul_eq_zero_of_le P (by omega) (by omega) hkill
  exact fun x => LinearMap.congr_fun hkill' x

/-- Ascending `E`-socle spectral annihilation: if a ring `E` acts on a left `ShiftLeavitt P`-module
`M` commuting with `ShiftLeavitt P` and `M` has a composition series over `E` of length `L`, then
`P_{max L 1}(z)^{(max L 1) · max L 1}` annihilates `M`. -/
theorem specPoly_pow_annihilate_of_compositionSeries {E : Type*} [Ring E]
    {M : Type*} [AddCommGroup M] [Module (ShiftLeavitt P) M] [Module E M]
    [SMulCommClass (ShiftLeavitt P) E M]
    (cs : CompositionSeries (Submodule E M)) (hhead : cs.head = ⊥) (hlast : cs.last = ⊤)
    (x : M) :
    ShiftLeavitt.specPoly P (max cs.length 1) ^ (max cs.length 1 * max cs.length 1) • x = 0 := by
  suffices h : ∀ (L : ℕ) (M : Type _) [AddCommGroup M] [Module (ShiftLeavitt P) M]
      [Module E M] [SMulCommClass (ShiftLeavitt P) E M]
      (cs : CompositionSeries (Submodule E M)),
      cs.head = ⊥ → cs.last = ⊤ → cs.length = L →
      ∀ x : M, ShiftLeavitt.specPoly P (max L 1) ^ (max L 1 * max L 1) • x = 0 from
    h cs.length M cs hhead hlast rfl x
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
    intro M _ _ _ _ cs hhead hlast hL x
    have hfl : IsFiniteLength E M := isFiniteLength_of_exists_compositionSeries ⟨cs, hhead, hlast⟩
    obtain ⟨hNoeth, hArt⟩ := (isFiniteLength_iff_isNoetherian_isArtinian (R := E) (M := M)).mp hfl
    have : IsNoetherian E M := hNoeth
    have : IsArtinian E M := hArt
    by_cases hL0 : L = 0
    · have hbt : (⊥ : Submodule E M) = ⊤ := by
        have h0eq : cs.head = cs.last := by
          change cs 0 = cs (Fin.last cs.length)
          congr 1; apply Fin.ext; simp [hL, hL0]
        exact hhead.symm.trans (h0eq.trans hlast)
      have hx0 : x = 0 := (Submodule.mem_bot _).mp (hbt.symm ▸ Submodule.mem_top)
      rw [hx0, smul_zero]
    · have hLpos : 1 ≤ L := Nat.pos_of_ne_zero hL0
      have hmaxL : max L 1 = L := Nat.max_eq_left hLpos
      -- Define the `E`-socle `soc = sSup {T | IsSimpleModule E T}`.
      let soc : Submodule E M := sSup { T : Submodule E M | IsSimpleModule E T }
      have hnt : Nontrivial M := by
        by_contra hnot
        have : Subsingleton M := not_nontrivial_iff_subsingleton.mp hnot
        have hstep := cs.step ⟨0, by omega⟩
        exact hstep.ne (Subsingleton.elim _ _)
      have hsoc_ne : soc ≠ ⊥ := by
        let T : Submodule E M := cs ⟨1, by omega⟩
        have hTcov : (⊥ : Submodule E M) ⋖ T := by
          have hs := cs.step ⟨0, by omega⟩
          have h0 : cs (Fin.castSucc (⟨0, by omega⟩ : Fin cs.length)) = ⊥ := hhead
          exact h0 ▸ hs
        have hTsimp : IsSimpleModule E T := isSimpleModule_iff_isAtom.mpr
          ⟨hTcov.ne', fun U hUT =>
            (eq_or_ne U ⊥).resolve_right fun hU =>
              absurd hUT (hTcov.2 (bot_lt_iff_ne_bot.mpr hU))⟩
        intro hbot
        exact hTcov.ne' (eq_bot_iff.mpr
          ((le_sSup (s := { U : Submodule E M | IsSimpleModule E U }) hTsimp).trans hbot.le))
      have hsoc_kill : ∀ y ∈ soc, ShiftLeavitt.specPoly P L ^ L • y = 0 := by
        let K : Submodule E M :=
          { carrier := { z : M | ShiftLeavitt.specPoly P L ^ L • z = 0 }
            zero_mem' := smul_zero _
            add_mem' := fun {z₁ z₂} h₁ h₂ => by
              change ShiftLeavitt.specPoly P L ^ L • (z₁ + z₂) = 0
              rw [smul_add, h₁, h₂, add_zero]
            smul_mem' := fun φ {z} hz => by
              change ShiftLeavitt.specPoly P L ^ L • (φ • z) = 0
              rw [smul_comm, hz, smul_zero] }
        have hle : soc ≤ K := sSup_le (s := { U : Submodule E M | IsSimpleModule E U })
          fun T hT => fun z hz => by
          have : IsSimpleModule E T := hT
          have hk := hom_simple_specPoly_annihilate P cs hhead hlast T.subtype ⟨z, hz⟩
          change ShiftLeavitt.specPoly P L ^ L • z = 0
          simpa [hL, hmaxL] using hk
        exact fun y hy => hle hy
      have hsoc_stable : ∀ (a : ShiftLeavitt P) {y : M}, y ∈ soc → a • y ∈ soc := by
        intro a
        let K : Submodule E M :=
          { carrier := { z : M | a • z ∈ soc }
            zero_mem' := by change a • (0 : M) ∈ soc; rw [smul_zero]; exact soc.zero_mem
            add_mem' := fun {z₁ z₂} h₁ h₂ => by
              change a • (z₁ + z₂) ∈ soc
              rw [smul_add]; exact soc.add_mem h₁ h₂
            smul_mem' := fun φ {z} hz => by
              change a • (φ • z) ∈ soc
              rw [smul_comm]; exact soc.smul_mem φ hz }
        have hle : soc ≤ K := sSup_le (s := { U : Submodule E M | IsSimpleModule E U })
          fun T hT => fun z hz => by
          have : IsSimpleModule E T := hT
          let fa : T →ₗ[E] M :=
            { toFun := fun u => a • u.1
              map_add' := fun u₁ u₂ => smul_add a u₁.1 u₂.1
              map_smul' := fun φ u => smul_comm a φ u.1 }
          rcases eq_bot_or_eq_top (LinearMap.ker fa) with hker | hker
          · have hinj : Function.Injective fa := LinearMap.ker_eq_bot.mp hker
            have hsimp_img : IsSimpleModule E (LinearMap.range fa) :=
              IsSimpleModule.congr (LinearEquiv.ofInjective fa hinj).symm
            exact le_sSup (s := { U : Submodule E M | IsSimpleModule E U }) hsimp_img
              ⟨⟨z, hz⟩, rfl⟩
          · have h0 : a • z = 0 :=
              LinearMap.mem_ker.mp
                (show (⟨z, hz⟩ : T) ∈ LinearMap.ker fa from hker ▸ Submodule.mem_top)
            change a • z ∈ soc
            rw [h0]; exact soc.zero_mem
        exact fun {y} hy => hle hy
      by_cases hsoc_top : soc = ⊤
      · rw [hmaxL]
        have h1 : ShiftLeavitt.specPoly P L ^ L • x = 0 :=
          hsoc_kill x (hsoc_top ▸ Submodule.mem_top)
        exact ShiftLeavitt.specPoly_pow_smul_eq_zero_of_le P le_rfl
          (Nat.le_mul_of_pos_right L hLpos) h1
      · -- Pass to the quotient `M ⧸ soc`, whose `E`-composition length `L'` satisfies `L' < L`.
        let smulQ : ShiftLeavitt P → M ⧸ soc → M ⧸ soc := fun a =>
          Quotient.lift (fun y => Submodule.Quotient.mk (a • y)) fun y₁ y₂ h12 => by
            apply (Submodule.Quotient.eq soc).mpr
            rw [← smul_sub]
            exact hsoc_stable a ((Submodule.Quotient.eq soc).mp (Quotient.sound h12))
        let : Module (ShiftLeavitt P) (M ⧸ soc) :=
          { smul := smulQ
            one_smul := fun q => Quotient.inductionOn' q fun y =>
              congrArg Submodule.Quotient.mk (one_smul _ y)
            mul_smul := fun a b q => Quotient.inductionOn' q fun y =>
              congrArg Submodule.Quotient.mk (mul_smul a b y)
            smul_zero := fun a => congrArg Submodule.Quotient.mk (smul_zero a)
            smul_add := fun a q₁ q₂ => Quotient.inductionOn₂' q₁ q₂ fun y₁ y₂ =>
              congrArg Submodule.Quotient.mk (smul_add a y₁ y₂)
            add_smul := fun a b q => Quotient.inductionOn' q fun y =>
              congrArg Submodule.Quotient.mk (add_smul a b y)
            zero_smul := fun q => Quotient.inductionOn' q fun y =>
              congrArg Submodule.Quotient.mk (zero_smul _ y) }
        have : SMulCommClass (ShiftLeavitt P) E (M ⧸ soc) :=
          ⟨fun a e q => Quotient.inductionOn' q fun y =>
            congrArg Submodule.Quotient.mk (smul_comm a e y)⟩
        obtain ⟨csQ, hQhead, hQlast⟩ :=
          exists_compositionSeries_of_isNoetherian_isArtinian E (M ⧸ soc)
        set L' := csQ.length
        have hL'lt : L' < L := by
          let W : Fin (L' + 2) → Submodule E M :=
            Fin.cases ⊥ (fun i => (csQ i).comap soc.mkQ)
          have hstrict : StrictMono W := by
            refine Fin.strictMono_iff_lt_succ.mpr fun j => ?_
            refine Fin.cases ?_ ?_ j
            · change (⊥ : Submodule E M) < (csQ.head).comap soc.mkQ
              rw [hQhead, Submodule.comap_bot, Submodule.ker_mkQ]
              exact bot_lt_iff_ne_bot.mpr hsoc_ne
            · intro i
              change (csQ i.castSucc).comap soc.mkQ < (csQ i.succ).comap soc.mkQ
              have hltQ : csQ i.castSucc < csQ i.succ := (csQ.step i).lt
              refine lt_of_le_of_ne (Submodule.comap_mono hltQ.le) fun heq => hltQ.ne ?_
              have hsurj := Submodule.mkQ_surjective soc
              ext q
              obtain ⟨y, rfl⟩ := hsurj q
              exact SetLike.ext_iff.mp heq y
          have hle := strict_chain_length_le_compositionSeries cs hhead hlast W hstrict
          omega
        have hL'pos : 1 ≤ L' := by
          by_contra h0
          have hL'0 : L' = 0 := by omega
          have hbtQ : (⊥ : Submodule E (M ⧸ soc)) = ⊤ := by
            have h0eq : csQ.head = csQ.last := by
              change csQ 0 = csQ (Fin.last csQ.length)
              congr 1; apply Fin.ext; simp [L', hL'0]
            exact hQhead.symm.trans (h0eq.trans hQlast)
          apply hsoc_top
          rw [eq_top_iff]
          intro y _
          have : (Submodule.Quotient.mk y : M ⧸ soc) ∈ (⊥ : Submodule E (M ⧸ soc)) :=
            hbtQ.symm ▸ Submodule.mem_top
          exact (Submodule.Quotient.mk_eq_zero soc).mp ((Submodule.mem_bot _).mp this)
        have hq0 := ih L' hL'lt (M ⧸ soc) csQ hQhead hQlast rfl (Submodule.Quotient.mk x)
        have hmaxL' : max L' 1 = L' := Nat.max_eq_left hL'pos
        rw [hmaxL'] at hq0
        have hq1 : ShiftLeavitt.specPoly P L ^ (L * L') • (Submodule.Quotient.mk x : M ⧸ soc) =
            0 :=
          ShiftLeavitt.specPoly_pow_smul_eq_zero_of_le P (le_of_lt hL'lt)
            (Nat.mul_le_mul (le_of_lt hL'lt) le_rfl) hq0
        have hmem : ShiftLeavitt.specPoly P L ^ (L * L') • x ∈ soc :=
          (Submodule.Quotient.mk_eq_zero soc).mp hq1
        have htot : ShiftLeavitt.specPoly P L ^ (L + L * L') • x = 0 := by
          rw [pow_add, mul_smul]
          exact hsoc_kill _ hmem
        rw [hmaxL]
        have hexp : L + L * L' ≤ L * L := by
          have : 1 + L' ≤ L := by omega
          calc L + L * L' = L * (1 + L') := by ring
            _ ≤ L * L := Nat.mul_le_mul_left L this
        exact ShiftLeavitt.specPoly_pow_smul_eq_zero_of_le P le_rfl hexp htot

end SpectralAnnihilation

/-! ### Section 4: Automatic Semisimplicity, Tree Decomposition, and Absence of Generic Modules -/

section EndofiniteClassification

variable {k : Type u} [Field k] (P : ShiftParams k)

private lemma isCoprime_X_sub_pow_of_ne {c₁ c₂ : k} (h : c₁ ≠ c₂) (R₁ R₂ : ℕ) :
    IsCoprime ((Polynomial.X - Polynomial.C c₁) ^ R₁) ((Polynomial.X - Polynomial.C c₂) ^ R₂) := by
  refine IsCoprime.pow ?_
  refine ⟨-Polynomial.C (c₁ - c₂)⁻¹, Polynomial.C (c₁ - c₂)⁻¹, ?_⟩
  have hne : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr h
  calc -Polynomial.C (c₁ - c₂)⁻¹ * (Polynomial.X - Polynomial.C c₁) +
        Polynomial.C (c₁ - c₂)⁻¹ * (Polynomial.X - Polynomial.C c₂)
      = Polynomial.C (c₁ - c₂)⁻¹ * Polynomial.C (c₁ - c₂) := by
        rw [map_sub]; ring
    _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hne, map_one]

private lemma isCoprime_X_sub_pow_prod {S : Finset ℤ} {n : ℤ} (hn : n ∉ S) (R : ℕ) :
    IsCoprime ((Polynomial.X - Polynomial.C (P.σ n)) ^ R)
      ((∏ m ∈ S, (Polynomial.X - Polynomial.C (P.σ m))) ^ R) := by
  rw [← Finset.prod_pow]
  refine IsCoprime.prod_right fun m hm => ?_
  exact isCoprime_X_sub_pow_of_ne
    (fun heq => hn (by have := P.σ_injective heq; rwa [this])) R R

private lemma genEig_eq_zero_of_not_mem_range {M : Type*} [AddCommGroup M]
    [Module (ShiftLeavitt P) M] {N R : ℕ}
    (hkill : ∀ x : M, ShiftLeavitt.specPoly P N ^ R • x = 0)
    {n : ℤ} (hn : ∀ j < N, n ≠ -(j : ℤ)) {x : M}
    (hx : (ShiftLeavitt.z P - algebraMap k _ (P.σ n)) ^ R • x = 0) : x = 0 := by
  classical
  let S : Finset ℤ := (Finset.range N).image (fun j : ℕ => -(j : ℤ))
  have hnS : n ∉ S := by
    intro hmem
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hmem
    exact hn j (Finset.mem_range.mp hj) heq.symm
  have hprod : ∏ m ∈ S, (Polynomial.X - Polynomial.C (P.σ m)) =
      ShiftLeavitt.specPolynomial P N := by
    dsimp [S, ShiftLeavitt.specPolynomial]
    exact Finset.prod_image fun a _ b _ hab => by omega
  obtain ⟨a, b, hab⟩ := isCoprime_X_sub_pow_prod P hnS R
  rw [hprod] at hab
  have hev := congrArg (fun p : k[X] => Polynomial.aeval (ShiftLeavitt.z P) p • x) hab
  simp only [map_add, map_mul, map_pow, map_sub, aeval_X, aeval_C, map_one, add_smul,
    mul_smul, one_smul] at hev
  change _ + Polynomial.aeval (ShiftLeavitt.z P) b • (ShiftLeavitt.specPoly P N ^ R • x) = x at hev
  rw [hx, hkill x, smul_zero, smul_zero, add_zero] at hev
  exact hev.symm

private lemma genEig_shift_q {M : Type*} [AddCommGroup M] [Module (ShiftLeavitt P) M]
    (b : Bool) (n : ℤ) (R : ℕ) {x : M}
    (hx : (ShiftLeavitt.z P - algebraMap k _ (P.σ n)) ^ R • x = 0) :
    (ShiftLeavitt.z P - algebraMap k _ (P.σ (n + 1))) ^ R • (ShiftLeavitt.qGen P b • x) = 0 := by
  rw [← mul_smul, ShiftLeavitt.z_sub_pow_mul_qGen, mul_smul, mul_smul, hx, smul_zero, smul_zero]

private lemma genEig_shift_p {M : Type*} [AddCommGroup M] [Module (ShiftLeavitt P) M]
    (b : Bool) (n : ℤ) (R : ℕ) {x : M}
    (hx : (ShiftLeavitt.z P - algebraMap k _ (P.σ n)) ^ R • x = 0) :
    (ShiftLeavitt.z P - algebraMap k _ (P.σ (n - 1))) ^ R • (ShiftLeavitt.pGen P b • x) = 0 := by
  rw [← mul_smul, ShiftLeavitt.z_sub_pow_mul_pGen, mul_smul, mul_smul, hx, smul_zero, smul_zero]

private lemma genEig_decomp {M : Type*} [AddCommGroup M] [Module (ShiftLeavitt P) M]
    (N R : ℕ) :
    ∀ x : M, ShiftLeavitt.specPoly P N ^ R • x = 0 →
      ∃ y : ℕ → M,
        (∀ j < N,
          (ShiftLeavitt.z P - algebraMap k (ShiftLeavitt P) (P.σ (-(j : ℤ)))) ^ R • y j = 0) ∧
        x = ∑ j ∈ Finset.range N, y j := by
  induction N with
  | zero =>
    intro x hx
    have h1 : ShiftLeavitt.specPoly P 0 = 1 := by
      simp [ShiftLeavitt.specPoly, ShiftLeavitt.specPolynomial]
    rw [h1, one_pow, one_smul] at hx
    exact ⟨fun _ => 0, fun _ hj => absurd hj (Nat.not_lt_zero _), by simp [hx]⟩
  | succ N ih =>
    intro x hx
    classical
    let S : Finset ℤ := (Finset.range N).image (fun j : ℕ => -(j : ℤ))
    have hNS : -(N : ℤ) ∉ S := by
      intro hm
      obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hm
      have := Finset.mem_range.mp hj
      omega
    have hprod : ∏ m ∈ S, (Polynomial.X - Polynomial.C (P.σ m)) =
        ShiftLeavitt.specPolynomial P N := by
      dsimp [S, ShiftLeavitt.specPolynomial]
      exact Finset.prod_image fun a _ b _ hab => by omega
    obtain ⟨a, b, hab⟩ := isCoprime_X_sub_pow_prod P hNS R
    rw [hprod] at hab
    let pN : k[X] := (Polynomial.X - Polynomial.C (P.σ (-(N : ℤ)))) ^ R
    let qN : k[X] := ShiftLeavitt.specPolynomial P N ^ R
    have hpq : pN * qN = ShiftLeavitt.specPolynomial P (N + 1) ^ R := by
      dsimp [pN, qN, ShiftLeavitt.specPolynomial]
      rw [Finset.prod_range_succ, mul_pow, mul_comm]
    let x₁ : M := Polynomial.aeval (ShiftLeavitt.z P) (a * pN) • x
    let x₂ : M := Polynomial.aeval (ShiftLeavitt.z P) (b * qN) • x
    have hsum_x : x = x₁ + x₂ := by
      dsimp [x₁, x₂]
      rw [← add_smul, ← map_add]
      have : a * pN + b * qN = 1 := hab
      rw [this, map_one, one_smul]
    have hx₁ : ShiftLeavitt.specPoly P N ^ R • x₁ = 0 := by
      dsimp [x₁, ShiftLeavitt.specPoly]
      rw [← map_pow, ← mul_smul, ← map_mul]
      have : qN * (a * pN) = a * (ShiftLeavitt.specPolynomial P (N + 1) ^ R) := by
        rw [← hpq]; ring
      change Polynomial.aeval (ShiftLeavitt.z P) (qN * (a * pN)) • x = 0
      rw [this, map_mul, map_pow, mul_smul]
      change Polynomial.aeval (ShiftLeavitt.z P) a • (ShiftLeavitt.specPoly P (N + 1) ^ R • x) = 0
      rw [hx, smul_zero]
    have hx₂ : (ShiftLeavitt.z P - algebraMap k _ (P.σ (-(N : ℤ)))) ^ R • x₂ = 0 := by
      have hev : (ShiftLeavitt.z P - algebraMap k _ (P.σ (-(N : ℤ)))) ^ R =
          Polynomial.aeval (ShiftLeavitt.z P) pN := by
        simp [pN]
      rw [hev]
      dsimp [x₂]
      rw [← mul_smul, ← map_mul]
      have : pN * (b * qN) = b * (ShiftLeavitt.specPolynomial P (N + 1) ^ R) := by
        rw [← hpq]; ring
      rw [this, map_mul, map_pow, mul_smul]
      change Polynomial.aeval (ShiftLeavitt.z P) b • (ShiftLeavitt.specPoly P (N + 1) ^ R • x) = 0
      rw [hx, smul_zero]
    obtain ⟨y, hy_eig, hy_sum⟩ := ih x₁ hx₁
    refine ⟨fun j => if j = N then x₂ else y j, fun j hj => ?_, ?_⟩
    · by_cases hjN : j = N
      · subst hjN; simpa using hx₂
      · simp only [if_neg hjN]
        exact hy_eig j (by omega)
    · rw [Finset.sum_range_succ, if_pos rfl,
        Finset.sum_congr rfl fun j hj => if_neg (ne_of_lt (Finset.mem_range.mp hj)),
        ← hy_sum, hsum_x]

private lemma z_sub_pow_comm_leafIdem (c : k) (R : ℕ) :
    (ShiftLeavitt.z P - algebraMap k _ c) ^ R * ShiftLeavitt.leafIdem P =
      ShiftLeavitt.leafIdem P * (ShiftLeavitt.z P - algebraMap k _ c) ^ R := by
  have h1 : (ShiftLeavitt.z P - algebraMap k _ c) * ShiftLeavitt.leafIdem P =
      ShiftLeavitt.leafIdem P * (ShiftLeavitt.z P - algebraMap k _ c) := by
    rw [sub_mul, mul_sub, ShiftLeavitt.z_comm_leafIdem, Algebra.commutes]
  induction R with
  | zero => simp
  | succ R ih => rw [pow_succ, mul_assoc, h1, ← mul_assoc, ih, mul_assoc, ← pow_succ]

private lemma leafIdem_eq_zero_on_neg_genEig {M : Type*} [AddCommGroup M]
    [Module (ShiftLeavitt P) M] {j R : ℕ} (hj : 1 ≤ j) {x : M}
    (hx : (ShiftLeavitt.z P - algebraMap k (ShiftLeavitt P) (P.σ (-(j : ℤ)))) ^ R • x = 0) :
    ShiftLeavitt.leafIdem P • x = 0 := by
  set y := ShiftLeavitt.leafIdem P • x
  have hyR : (ShiftLeavitt.z P - algebraMap k (ShiftLeavitt P) (P.σ (-(j : ℤ)))) ^ R • y = 0 := by
    dsimp [y]
    rw [← mul_smul, z_sub_pow_comm_leafIdem, mul_smul, hx, smul_zero]
  have hy0 : ShiftLeavitt.z P • y = algebraMap k (ShiftLeavitt P) (P.σ 0) • y := by
    have h := congrArg (· • x) (ShiftLeavitt.z_sub_σ0_mul_leafIdem P)
    simp only [mul_smul, sub_smul, zero_smul] at h
    exact sub_eq_zero.mp h
  have hpow : ∀ t : ℕ,
      (ShiftLeavitt.z P - algebraMap k (ShiftLeavitt P) (P.σ (-(j : ℤ)))) ^ t • y =
        algebraMap k (ShiftLeavitt P) ((P.σ 0 - P.σ (-(j : ℤ))) ^ t) • y := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ', mul_smul, ih, ← mul_smul, ← Algebra.commutes, mul_smul, sub_smul, hy0,
        ← sub_smul, ← map_sub, ← mul_smul, ← map_mul, ← pow_succ]
  have h0 : algebraMap k (ShiftLeavitt P) ((P.σ 0 - P.σ (-(j : ℤ))) ^ R) • y = 0 :=
    (hpow R).symm.trans hyR
  have hne : (P.σ 0 - P.σ (-(j : ℤ))) ^ R ≠ 0 :=
    pow_ne_zero R (P.σ_sub_ne_zero (by omega))
  have hinv :=
    congrArg (algebraMap k (ShiftLeavitt P) (((P.σ 0 - P.σ (-(j : ℤ))) ^ R)⁻¹) • ·) h0
  rw [← mul_smul, ← map_mul, inv_mul_cancel₀ hne, map_one, one_smul, smul_zero] at hinv
  exact hinv

private lemma genEig_jordan_elimination {M : Type*} [AddCommGroup M] [Module (ShiftLeavitt P) M]
    {N R : ℕ} (hkill : ∀ x : M, ShiftLeavitt.specPoly P N ^ R • x = 0) :
    ∀ j < N, ∀ x : M,
      (ShiftLeavitt.z P - algebraMap k (ShiftLeavitt P) (P.σ (-(j : ℤ)))) ^ R • x = 0 →
      (ShiftLeavitt.z P - algebraMap k (ShiftLeavitt P) (P.σ (-(j : ℤ)))) • x = 0 := by
  intro j
  induction j with
  | zero =>
    intro _ x hx
    simp only [Nat.cast_zero, neg_zero] at hx ⊢
    have hq0 : ShiftLeavitt.q₀ P • x = 0 := by
      have hsh := genEig_shift_q P false 0 R hx
      rw [zero_add] at hsh
      exact genEig_eq_zero_of_not_mem_range P hkill (fun i _ => by omega) hsh
    have hlx : ShiftLeavitt.leafIdem P • x = x := by
      dsimp [ShiftLeavitt.leafIdem]
      rw [sub_smul, one_smul, mul_smul, hq0, smul_zero, sub_zero]
    rw [← hlx, ← mul_smul, ShiftLeavitt.z_sub_σ0_mul_leafIdem, zero_smul]
  | succ j ih =>
    intro hj x hx
    have hl0 : ShiftLeavitt.leafIdem P • x = 0 :=
      leafIdem_eq_zero_on_neg_genEig P (Nat.succ_pos j) hx
    have hpq : ShiftLeavitt.p₀ P • (ShiftLeavitt.q₀ P • x) = x := by
      dsimp [ShiftLeavitt.leafIdem] at hl0
      rw [sub_smul, one_smul, mul_smul] at hl0
      exact (sub_eq_zero.mp hl0).symm
    have hq_gen : (ShiftLeavitt.z P - algebraMap k (ShiftLeavitt P) (P.σ (-(j : ℤ)))) ^ R •
        (ShiftLeavitt.q₀ P • x) = 0 := by
      have hsh := genEig_shift_q P false (-((j + 1 : ℕ) : ℤ)) R hx
      have hidx : -((j + 1 : ℕ) : ℤ) + 1 = -(j : ℤ) := by push_cast; ring
      rwa [hidx] at hsh
    have hq_eig : (ShiftLeavitt.z P - algebraMap k (ShiftLeavitt P) (P.σ (-(j : ℤ)))) •
        (ShiftLeavitt.q₀ P • x) = 0 :=
      ih (Nat.lt_of_succ_lt hj) _ hq_gen
    have hidx' : -(j : ℤ) - 1 = -((j + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [← hpq, ← hidx']
    change (ShiftLeavitt.z P - algebraMap k _ (P.σ (-(j : ℤ) - 1))) •
      (ShiftLeavitt.pGen P false • (ShiftLeavitt.q₀ P • x)) = 0
    rw [← mul_smul, ShiftLeavitt.z_sub_mul_pGen, mul_smul, mul_smul, hq_eig, smul_zero, smul_zero]

/-- Automatic Jordan-block elimination: for every left `ShiftLeavitt P`-module `M`, if `P_N(z)^R`
annihilates `M` for some `R : ℕ`, then `P_N(z)` itself annihilates `M`. -/
theorem specPoly_annihilate_of_pow_annihilate {M : Type*} [AddCommGroup M]
    [Module (ShiftLeavitt P) M] {N R : ℕ}
    (hkill : ∀ x : M, ShiftLeavitt.specPoly P N ^ R • x = 0) (x : M) :
    ShiftLeavitt.specPoly P N • x = 0 := by
  obtain ⟨y, hy_gen, rfl⟩ := genEig_decomp P N R x (hkill x)
  rw [Finset.smul_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hjlt : j < N := Finset.mem_range.mp hj
  have hy1 := genEig_jordan_elimination P hkill j hjlt (y j) (hy_gen j hjlt)
  obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem
    (fun i : ℕ => Polynomial.X - Polynomial.C (P.σ (-(i : ℤ)))) hj
  have hsp : ShiftLeavitt.specPoly P N =
      Polynomial.aeval (ShiftLeavitt.z P) q *
        (ShiftLeavitt.z P - algebraMap k (ShiftLeavitt P) (P.σ (-(j : ℤ)))) := by
    change Polynomial.aeval (ShiftLeavitt.z P) (ShiftLeavitt.specPolynomial P N) = _
    have hq' : ShiftLeavitt.specPolynomial P N =
        q * (Polynomial.X - Polynomial.C (P.σ (-(j : ℤ)))) := by rw [mul_comm]; exact hq
    rw [hq', _root_.map_mul, map_sub, aeval_X, aeval_C]
  rw [hsp, mul_smul, hy1, smul_zero]

/-- Every endofinite left `ShiftLeavitt P`-module `M` is annihilated by a single squarefree spectral
polynomial `P_N(z)` (with `N = max L 1` for any `End(M)`-composition length `L` of `M`). -/
theorem specPoly_annihilate_of_endofinite {M : Type*} [AddCommGroup M]
    [Module (ShiftLeavitt P) M] (hfl : IsFiniteLength (Module.End (ShiftLeavitt P) M) M) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ x : M, ShiftLeavitt.specPoly P N • x = 0 := by
  obtain ⟨hN, hA⟩ := (isFiniteLength_iff_isNoetherian_isArtinian
    (R := Module.End (ShiftLeavitt P) M) (M := M)).mp hfl
  have : IsNoetherian (Module.End (ShiftLeavitt P) M) M := hN
  have : IsArtinian (Module.End (ShiftLeavitt P) M) M := hA
  have : SMulCommClass (ShiftLeavitt P) (Module.End (ShiftLeavitt P) M) M :=
    ⟨fun a φ x => (φ.map_smul a x).symm⟩
  obtain ⟨cs, hhead, hlast⟩ :=
    exists_compositionSeries_of_isNoetherian_isArtinian (Module.End (ShiftLeavitt P) M) M
  refine ⟨max cs.length 1, le_max_right _ _, ?_⟩
  exact specPoly_annihilate_of_pow_annihilate P
    (specPoly_pow_annihilate_of_compositionSeries P cs hhead hlast)

/-! #### Canonical complete-binary-tree direct-sum decomposition of `P_N(z)`-torsion modules -/

/-- Carrier subtype of the height-`(-t)` root subspace
`RootSpace P M t = {x ∈ M | z • x = σ(-t) • x ∧ rootIdem • x = x}`. -/
def RootSpace (P : ShiftParams k) (M : Type v) [AddCommGroup M] [Module (ShiftLeavitt P) M]
    (t : ℕ) : Type v :=
  { x : M // ShiftLeavitt.z P • x = algebraMap k (ShiftLeavitt P) (P.σ (-(t : ℤ))) • x ∧
    ShiftLeavitt.rootIdem P • x = x }

section RootSpaceAlgebra

variable {P} {M : Type v} [AddCommGroup M] [Module (ShiftLeavitt P) M]

lemma rootSpace_zero (t : ℕ) :
    ShiftLeavitt.z P • (0 : M) = algebraMap k (ShiftLeavitt P) (P.σ (-(t : ℤ))) • (0 : M) ∧
      ShiftLeavitt.rootIdem P • (0 : M) = 0 :=
  ⟨by simp, by simp⟩

lemma rootSpace_add {t : ℕ} {x y : M}
    (hx : ShiftLeavitt.z P • x = algebraMap k (ShiftLeavitt P) (P.σ (-(t : ℤ))) • x ∧
      ShiftLeavitt.rootIdem P • x = x)
    (hy : ShiftLeavitt.z P • y = algebraMap k (ShiftLeavitt P) (P.σ (-(t : ℤ))) • y ∧
      ShiftLeavitt.rootIdem P • y = y) :
    ShiftLeavitt.z P • (x + y) = algebraMap k (ShiftLeavitt P) (P.σ (-(t : ℤ))) • (x + y) ∧
      ShiftLeavitt.rootIdem P • (x + y) = x + y :=
  ⟨by rw [smul_add, hx.1, hy.1, smul_add], by rw [smul_add, hx.2, hy.2]⟩

lemma rootSpace_neg {t : ℕ} {x : M}
    (hx : ShiftLeavitt.z P • x = algebraMap k (ShiftLeavitt P) (P.σ (-(t : ℤ))) • x ∧
      ShiftLeavitt.rootIdem P • x = x) :
    ShiftLeavitt.z P • (-x) = algebraMap k (ShiftLeavitt P) (P.σ (-(t : ℤ))) • (-x) ∧
      ShiftLeavitt.rootIdem P • (-x) = -x :=
  ⟨by rw [smul_neg, hx.1, smul_neg], by rw [smul_neg, hx.2]⟩

lemma rootSpace_smul {t : ℕ} (c : k) {x : M}
    (hx : ShiftLeavitt.z P • x = algebraMap k (ShiftLeavitt P) (P.σ (-(t : ℤ))) • x ∧
      ShiftLeavitt.rootIdem P • x = x) :
    ShiftLeavitt.z P • (algebraMap k (ShiftLeavitt P) c • x) =
        algebraMap k (ShiftLeavitt P) (P.σ (-(t : ℤ))) •
          (algebraMap k (ShiftLeavitt P) c • x) ∧
      ShiftLeavitt.rootIdem P • (algebraMap k (ShiftLeavitt P) c • x) =
        algebraMap k (ShiftLeavitt P) c • x :=
  ⟨by rw [← mul_smul, ← Algebra.commutes, mul_smul, hx.1, ← mul_smul, ← Algebra.commutes, mul_smul],
    by rw [← mul_smul, ← Algebra.commutes, mul_smul, hx.2]⟩

lemma rootSpace_nsmul {t : ℕ} (n : ℕ) (x : RootSpace P M t) :
    ShiftLeavitt.z P • (n • x.1) =
        algebraMap k (ShiftLeavitt P) (P.σ (-(t : ℤ))) • (n • x.1) ∧
      ShiftLeavitt.rootIdem P • (n • x.1) = n • x.1 :=
  ⟨by rw [smul_comm, x.2.1, smul_comm], by rw [smul_comm, x.2.2]⟩

lemma rootSpace_zsmul {t : ℕ} (n : ℤ) (x : RootSpace P M t) :
    ShiftLeavitt.z P • (n • x.1) =
        algebraMap k (ShiftLeavitt P) (P.σ (-(t : ℤ))) • (n • x.1) ∧
      ShiftLeavitt.rootIdem P • (n • x.1) = n • x.1 :=
  ⟨by rw [smul_comm, x.2.1, smul_comm], by rw [smul_comm, x.2.2]⟩

noncomputable instance instAddCommGroupRootSpace (t : ℕ) : AddCommGroup (RootSpace P M t) where
  zero := ⟨0, rootSpace_zero t⟩
  add x y := ⟨x.1 + y.1, rootSpace_add x.2 y.2⟩
  neg x := ⟨-x.1, rootSpace_neg x.2⟩
  nsmul n x := ⟨n • x.1, rootSpace_nsmul n x⟩
  zsmul n x := ⟨n • x.1, rootSpace_zsmul n x⟩
  add_assoc _ _ _ := Subtype.ext (add_assoc _ _ _)
  zero_add _ := Subtype.ext (zero_add _)
  add_zero _ := Subtype.ext (add_zero _)
  add_comm _ _ := Subtype.ext (add_comm _ _)
  neg_add_cancel _ := Subtype.ext (neg_add_cancel _)
  nsmul_zero _ := Subtype.ext (zero_smul ℕ _)
  nsmul_succ _ _ := Subtype.ext (succ_nsmul _ _)
  zsmul_zero' _ := Subtype.ext (zero_smul ℤ _)
  zsmul_succ' _ _ := Subtype.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := Subtype.ext (SubNegMonoid.zsmul_neg' _ _)

lemma rootSpace_one_smul {t : ℕ} (x : RootSpace P M t) :
    (⟨algebraMap k (ShiftLeavitt P) 1 • x.1, rootSpace_smul 1 x.2⟩ : RootSpace P M t) = x := by
  apply Subtype.ext; change algebraMap k (ShiftLeavitt P) 1 • x.1 = x.1; rw [map_one, one_smul]

lemma rootSpace_zero_smul {t : ℕ} (x : RootSpace P M t) :
    (⟨algebraMap k (ShiftLeavitt P) 0 • x.1, rootSpace_smul 0 x.2⟩ : RootSpace P M t) =
      (0 : RootSpace P M t) := by
  apply Subtype.ext; change algebraMap k (ShiftLeavitt P) 0 • x.1 = (0 : M)
  rw [map_zero, zero_smul]

lemma rootSpace_mul_smul {t : ℕ} (c₁ c₂ : k) (x : RootSpace P M t) :
    (⟨algebraMap k (ShiftLeavitt P) (c₁ * c₂) • x.1, rootSpace_smul (c₁ * c₂) x.2⟩ :
      RootSpace P M t) =
      ⟨algebraMap k (ShiftLeavitt P) c₁ • (algebraMap k (ShiftLeavitt P) c₂ • x.1),
        rootSpace_smul c₁ (rootSpace_smul c₂ x.2)⟩ := by
  apply Subtype.ext
  change algebraMap k (ShiftLeavitt P) (c₁ * c₂) • x.1 = _
  rw [map_mul, mul_smul]

lemma rootSpace_add_smul {t : ℕ} (c₁ c₂ : k) (x : RootSpace P M t) :
    (⟨algebraMap k (ShiftLeavitt P) (c₁ + c₂) • x.1, rootSpace_smul (c₁ + c₂) x.2⟩ :
      RootSpace P M t) =
      ⟨algebraMap k (ShiftLeavitt P) c₁ • x.1 + algebraMap k (ShiftLeavitt P) c₂ • x.1,
        rootSpace_add (rootSpace_smul c₁ x.2) (rootSpace_smul c₂ x.2)⟩ := by
  apply Subtype.ext
  change algebraMap k (ShiftLeavitt P) (c₁ + c₂) • x.1 = _
  rw [map_add, add_smul]

noncomputable instance instModuleRootSpace (t : ℕ) : Module k (RootSpace P M t) where
  smul c x := ⟨algebraMap k (ShiftLeavitt P) c • x.1, rootSpace_smul c x.2⟩
  one_smul := rootSpace_one_smul
  mul_smul := rootSpace_mul_smul
  smul_zero _ := Subtype.ext (smul_zero _)
  smul_add _ x y := Subtype.ext (smul_add _ x.1 y.1)
  add_smul := rootSpace_add_smul
  zero_smul := rootSpace_zero_smul

/-- The isotypic model `TreeNode m → V` representing `S_m ⊗_k V` for any `k`-vector space `V`. -/
def TreeIsotypic (_ : ShiftParams k) (m : ℕ) (V : Type v) : Type v :=
  TreeNode m → V

instance instAddCommGroupTreeIsotypic (m : ℕ) (V : Type v) [AddCommGroup V] :
    AddCommGroup (TreeIsotypic P m V) :=
  inferInstanceAs (AddCommGroup (TreeNode m → V))

instance instModuleFieldTreeIsotypic (m : ℕ) (V : Type v) [AddCommGroup V] [Module k V] :
    Module k (TreeIsotypic P m V) :=
  inferInstanceAs (Module k (TreeNode m → V))

lemma treeIsoAct_map_add {m : ℕ} {V : Type v} [AddCommGroup V] [Module k V]
    (a : ShiftLeavitt P) (g₁ g₂ : TreeIsotypic P m V) :
    (fun u => ∑ v : TreeNode m, treeRep P m a (treeBasis k m v) u • (g₁ + g₂) v) =
      (fun u => ∑ v : TreeNode m, treeRep P m a (treeBasis k m v) u • g₁ v) +
      (fun u => ∑ v : TreeNode m, treeRep P m a (treeBasis k m v) u • g₂ v) := by
  funext u
  change (∑ v : TreeNode m, treeRep P m a (treeBasis k m v) u • (g₁ v + g₂ v)) =
    (∑ v : TreeNode m, treeRep P m a (treeBasis k m v) u • g₁ v) +
    (∑ v : TreeNode m, treeRep P m a (treeBasis k m v) u • g₂ v)
  simp only [smul_add, Finset.sum_add_distrib]

lemma treeIsoAct_map_smul {m : ℕ} {V : Type v} [AddCommGroup V] [Module k V]
    (a : ShiftLeavitt P) (c : k) (g : TreeIsotypic P m V) :
    (fun u => ∑ v : TreeNode m, treeRep P m a (treeBasis k m v) u • (c • g) v) =
      c • (fun u => ∑ v : TreeNode m, treeRep P m a (treeBasis k m v) u • g v) := by
  funext u
  change (∑ v : TreeNode m, treeRep P m a (treeBasis k m v) u • (c • g v)) =
    c • ∑ v : TreeNode m, treeRep P m a (treeBasis k m v) u • g v
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun v _ => smul_comm _ c (g v)

noncomputable def treeIsoAct {m : ℕ} {V : Type v} [AddCommGroup V] [Module k V]
    (a : ShiftLeavitt P) : Module.End k (TreeIsotypic P m V) where
  toFun g u := ∑ v : TreeNode m, treeRep P m a (treeBasis k m v) u • g v
  map_add' := treeIsoAct_map_add a
  map_smul' := treeIsoAct_map_smul a

lemma treeIsoAct_algHom_mul {m : ℕ} {V : Type v} [AddCommGroup V] [Module k V]
    (a b : ShiftLeavitt P) :
    treeIsoAct (P := P) (m := m) (V := V) (a * b) =
      treeIsoAct (P := P) a * treeIsoAct (P := P) b := by
  refine LinearMap.ext fun g => funext fun u => ?_
  change (∑ v : TreeNode m, treeRep P m (a * b) (treeBasis k m v) u • g v) =
    ∑ w : TreeNode m, treeRep P m a (treeBasis k m w) u •
      (∑ v : TreeNode m, treeRep P m b (treeBasis k m v) w • g v)
  symm
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hmul : treeRep P m (a * b) (treeBasis k m v) u =
      ∑ w : TreeNode m,
        treeRep P m a (treeBasis k m w) u * treeRep P m b (treeBasis k m v) w := by
    rw [map_mul, Module.End.mul_apply]
    have hsum := eq_sum_treeBasis (treeRep P m b (treeBasis k m v))
    conv_lhs => rw [hsum]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [hmul, Finset.sum_smul]
  exact Finset.sum_congr rfl fun w _ => (mul_smul _ _ _).symm

lemma treeIsoAct_algHom_one {m : ℕ} {V : Type v} [AddCommGroup V] [Module k V] :
    treeIsoAct (P := P) (m := m) (V := V) 1 = 1 := by
  refine LinearMap.ext fun g => funext fun u => ?_
  change (∑ v : TreeNode m, treeRep P m 1 (treeBasis k m v) u • g v) = g u
  simp only [map_one, Module.End.one_apply, treeBasis_eval, ite_smul, one_smul, zero_smul]
  exact (Finset.sum_eq_single u (fun v _ hvu => if_neg hvu.symm)
    (fun h => absurd (Finset.mem_univ u) h)).trans (if_pos rfl)

lemma treeIsoAct_algHom_add {m : ℕ} {V : Type v} [AddCommGroup V] [Module k V]
    (a b : ShiftLeavitt P) :
    treeIsoAct (P := P) (m := m) (V := V) (a + b) =
      treeIsoAct (P := P) a + treeIsoAct (P := P) b := by
  refine LinearMap.ext fun g => funext fun u => ?_
  change (∑ v, treeRep P m (a + b) (treeBasis k m v) u • g v) =
    (∑ v, treeRep P m a (treeBasis k m v) u • g v) +
    (∑ v, treeRep P m b (treeBasis k m v) u • g v)
  simp only [map_add, LinearMap.add_apply, Pi.add_apply, add_smul, Finset.sum_add_distrib]

lemma treeIsoAct_algHom_commutes {m : ℕ} {V : Type v} [AddCommGroup V] [Module k V]
    (c : k) :
    treeIsoAct (P := P) (m := m) (V := V) (algebraMap k (ShiftLeavitt P) c) =
      algebraMap k (Module.End k (TreeIsotypic P m V)) c := by
  refine LinearMap.ext fun g => funext fun u => ?_
  have hcomm : ∀ v : TreeNode m,
      treeRep P m (algebraMap k (ShiftLeavitt P) c) (treeBasis k m v) u =
        c * treeBasis k m v u := fun v => by
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    rfl
  change (∑ v : TreeNode m, treeRep P m (algebraMap k _ c) (treeBasis k m v) u • g v) = c • g u
  simp only [hcomm, treeBasis_eval, mul_ite, mul_one, mul_zero, ite_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

lemma treeIsoAct_algHom_zero {m : ℕ} {V : Type v} [AddCommGroup V] [Module k V] :
    treeIsoAct (P := P) (m := m) (V := V) 0 = 0 := by
  refine LinearMap.ext fun g => funext fun u => ?_
  change (∑ v : TreeNode m, treeRep P m 0 (treeBasis k m v) u • g v) = 0
  simp only [map_zero, LinearMap.zero_apply, Pi.zero_apply, zero_smul, Finset.sum_const_zero]

noncomputable def treeIsoRingHom (m : ℕ) (V : Type v) [AddCommGroup V] [Module k V] :
    ShiftLeavitt P →+* Module.End k (TreeIsotypic P m V) where
  toFun := treeIsoAct (P := P) (m := m) (V := V)
  map_one' := treeIsoAct_algHom_one
  map_mul' := treeIsoAct_algHom_mul
  map_zero' := treeIsoAct_algHom_zero
  map_add' := treeIsoAct_algHom_add

noncomputable instance instModuleShiftLeavittTreeIsotypic (m : ℕ) (V : Type v)
    [AddCommGroup V] [Module k V] : Module (ShiftLeavitt P) (TreeIsotypic P m V) :=
  Module.compHom (TreeIsotypic P m V) (treeIsoRingHom (P := P) m V)

lemma treeIso_smul_algebraMap {m : ℕ} {V : Type v} [AddCommGroup V] [Module k V]
    (c : k) (g : TreeIsotypic P m V) :
    algebraMap k (ShiftLeavitt P) c • g = c • g := by
  change treeIsoAct (P := P) (algebraMap k (ShiftLeavitt P) c) g = c • g
  rw [treeIsoAct_algHom_commutes, Algebra.algebraMap_eq_smul_one]
  rfl

lemma qWord_rootSpace_eig {t : ℕ} (r : RootSpace P M t) (w : List Bool)
    (hw : w.length ≤ t) :
    ShiftLeavitt.z P • (ShiftLeavitt.qWord P w • r.1) =
      algebraMap k (ShiftLeavitt P) (P.σ (-((t - w.length : ℕ) : ℤ))) •
        (ShiftLeavitt.qWord P w • r.1) := by
  induction w with
  | nil => simpa [ShiftLeavitt.qWord] using r.2.1
  | cons b w ih =>
    have hw' : w.length ≤ t := Nat.le_of_succ_le hw
    simp only [ShiftLeavitt.qWord, mul_smul, List.length_cons]
    have hlt : w.length + 1 ≤ t := hw
    have hidx : -((t - (w.length + 1) : ℕ) : ℤ) = -((t - w.length : ℕ) : ℤ) + 1 := by omega
    rw [hidx]
    have hsh := genEig_shift_q P (M := M) b (-((t - w.length : ℕ) : ℤ)) 1
      (by rw [pow_one, sub_smul, ih hw', sub_self])
    rw [pow_one, sub_smul] at hsh
    exact sub_eq_zero.mp hsh

lemma pGen_qWord_rootSpace {t : ℕ} (r : RootSpace P M t) (b : Bool) (w : List Bool)
    (hw : w.length ≤ t) :
    ShiftLeavitt.pGen P b • (ShiftLeavitt.qWord P w • r.1) =
      match w with
      | [] => 0
      | b' :: w' => if b' = b then ShiftLeavitt.qWord P w' • r.1 else 0 := by
  cases w with
  | nil =>
    simp only [ShiftLeavitt.qWord, one_smul]
    rw [← r.2.2, ← mul_smul, ShiftLeavitt.pGen_mul_rootIdem, zero_smul]
  | cons b' w' =>
    simp only [ShiftLeavitt.qWord, mul_smul]
    rw [← mul_smul, ShiftLeavitt.pGen_mul_qGen]
    by_cases hb : b = b'
    · subst hb
      rw [if_pos rfl, if_pos rfl]
      have hpos : 1 ≤ t - w'.length := by simp only [List.length_cons] at hw; omega
      have heig := qWord_rootSpace_eig r w' (by simp only [List.length_cons] at hw; omega)
      have hl0 : ShiftLeavitt.leafIdem P • (ShiftLeavitt.qWord P w' • r.1) = 0 :=
        leafIdem_eq_zero_on_neg_genEig P hpos (R := 1)
          (by rw [pow_one, sub_smul, heig, sub_self])
      dsimp [ShiftLeavitt.leafIdem, ShiftLeavitt.internalIdem] at hl0 ⊢
      rw [sub_smul, one_smul] at hl0
      exact (sub_eq_zero.mp hl0).symm
    · have hne : b' ≠ b := Ne.symm hb
      simp [hb, hne]

lemma rootIdem_pWord_qWord_rootSpace {t : ℕ} (r : RootSpace P M t) (v w : List Bool)
    (hw : w.length ≤ t) :
    ShiftLeavitt.rootIdem P • (ShiftLeavitt.pWord P v • (ShiftLeavitt.qWord P w • r.1)) =
      if w = v then r.1 else 0 := by
  induction v generalizing w with
  | nil =>
    simp only [ShiftLeavitt.pWord, one_smul]
    cases w with
    | nil => simpa [ShiftLeavitt.qWord] using r.2.2
    | cons b w' =>
      simp only [ShiftLeavitt.qWord, mul_smul]
      rw [← mul_smul, ShiftLeavitt.rootIdem_mul_qGen, zero_smul]
      simp
  | cons b v ih =>
    simp only [ShiftLeavitt.pWord, mul_smul, pGen_qWord_rootSpace r b w hw]
    cases w with
    | nil => simp
    | cons b' w' =>
      by_cases hb : b' = b
      · subst hb
        have hw' : w'.length ≤ t := by simp only [List.length_cons] at hw; omega
        simp [ih w' hw']
      · simp [hb]

lemma treeSum_map_smul {N : ℕ}
    (hkill : ∀ x : M, ShiftLeavitt.specPoly P N • x = 0)
    (a : ShiftLeavitt P) (f : ∀ t : Fin N, TreeIsotypic P (t.1 + 1) (RootSpace P M t.1)) :
    (∑ t : Fin N, ∑ u : TreeNode (t.1 + 1),
        ShiftLeavitt.qWord P u.1 • ((a • f t) u).1) =
      a • ∑ t : Fin N, ∑ u : TreeNode (t.1 + 1),
        ShiftLeavitt.qWord P u.1 • (f t u).1 := by
  have hsingle : ∀ (t : Fin N) (g : TreeIsotypic P (t.1 + 1) (RootSpace P M t.1))
      (b : ShiftLeavitt P),
      (∑ u : TreeNode (t.1 + 1), ShiftLeavitt.qWord P u.1 • ((b • g) u).1) =
        b • ∑ u : TreeNode (t.1 + 1), ShiftLeavitt.qWord P u.1 • (g u).1 := by
    intro t g b
    let m := t.1 + 1
    have hlin : ∀ (b' : ShiftLeavitt P),
        (∀ v : TreeNode m, ∀ r : RootSpace P M t.1,
          (∑ u : TreeNode m,
              ShiftLeavitt.qWord P u.1 •
                (treeRep P m b' (treeBasis k m v) u • r).1) =
            b' • (ShiftLeavitt.qWord P v.1 • r.1)) →
        ∀ g' : TreeIsotypic P m (RootSpace P M t.1),
          (∑ u : TreeNode m, ShiftLeavitt.qWord P u.1 • ((b' • g') u).1) =
            b' • ∑ u : TreeNode m, ShiftLeavitt.qWord P u.1 • (g' u).1 := by
      intro b' hb' g'
      have hval : ∀ u : TreeNode m,
          ShiftLeavitt.qWord P u.1 • ((b' • g') u).1 =
            ∑ v : TreeNode m,
              ShiftLeavitt.qWord P u.1 • (treeRep P m b' (treeBasis k m v) u • g' v).1 := by
        intro u
        let valAdd : RootSpace P M t.1 →+ M :=
          { toFun := Subtype.val, map_zero' := rfl, map_add' := fun _ _ => rfl }
        have hu : ((b' • g') u).1 =
            ∑ v : TreeNode m, (treeRep P m b' (treeBasis k m v) u • g' v).1 :=
          map_sum valAdd _ _
        rw [hu, Finset.smul_sum]
      rw [Finset.sum_congr rfl fun u _ => hval u, Finset.sum_comm, Finset.smul_sum]
      exact Finset.sum_congr rfl fun v _ => hb' v (g' v)
    refine ShiftLeavitt.induction_on
      (motive := fun b' : ShiftLeavitt P => ∀ g' : TreeIsotypic P (t.1 + 1) (RootSpace P M t.1),
        (∑ u : TreeNode (t.1 + 1), ShiftLeavitt.qWord P u.1 • ((b' • g') u).1) =
          b' • ∑ u : TreeNode (t.1 + 1), ShiftLeavitt.qWord P u.1 • (g' u).1)
      (fun c g' => ?_) (fun g' => hlin _ (fun v r => ?_) g')
      (fun g' => hlin _ (fun v r => ?_) g') (fun g' => hlin _ (fun v r => ?_) g')
      (fun g' => hlin _ (fun v r => ?_) g') (fun g' => hlin _ (fun v r => ?_) g')
      (fun b₁ b₂ hb₁ hb₂ g' => by rw [mul_smul, hb₁, hb₂, mul_smul])
      (fun b₁ b₂ hb₁ hb₂ g' => by
        have hadd : ∀ u, (((b₁ + b₂) • g') u).1 = ((b₁ • g') u).1 + ((b₂ • g') u).1 :=
          fun u => by rw [add_smul]; rfl
        simp_rw [hadd, smul_add]
        rw [Finset.sum_add_distrib, hb₁, hb₂, add_smul])
      b g
    · simp_rw [treeIso_smul_algebraMap]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      change ShiftLeavitt.qWord P u.1 • (algebraMap k (ShiftLeavitt P) c • (g' u).1) = _
      rw [← mul_smul, ← Algebra.commutes, mul_smul]
    · -- Generator `q₀`
      change (∑ u : TreeNode m, ShiftLeavitt.qWord P u.1 •
          (treeRep P m (ShiftLeavitt.qGen P false) (treeBasis k m v) u • r).1) =
        ShiftLeavitt.qGen P false • (ShiftLeavitt.qWord P v.1 • r.1)
      rw [treeRep_qGen_basis]
      by_cases hlen : v.1.length + 1 < m
      · rw [dif_pos hlen]
        let v1 : TreeNode m := ⟨false :: v.1, hlen⟩
        have hterm : ∀ u : TreeNode m,
            ShiftLeavitt.qWord P u.1 • (treeBasis k m v1 u • r).1 =
              if u = v1 then ShiftLeavitt.qWord P (false :: v.1) • r.1 else 0 := by
          intro u
          rw [treeBasis_eval]
          by_cases hu : u = v1
          · subst hu; rw [if_pos rfl, if_pos rfl, one_smul]
          · rw [if_neg hu, if_neg hu, zero_smul]; exact smul_zero _
        rw [Finset.sum_congr rfl fun u _ => hterm u,
          Finset.sum_eq_single v1 (fun u _ hu => if_neg hu)
            (fun h => absurd (Finset.mem_univ v1) h), if_pos rfl]
        change (ShiftLeavitt.qGen P false * ShiftLeavitt.qWord P v.1) • r.1 = _
        exact mul_smul _ _ r.1
      · simp only [dif_neg hlen, Pi.zero_apply, zero_smul]
        have hv_eq : v.1.length = t.1 := by have := v.2; omega
        have heig := qWord_rootSpace_eig r v.1 (le_of_eq hv_eq)
        rw [hv_eq, Nat.sub_self, Nat.cast_zero, neg_zero] at heig
        have hsh := genEig_shift_q P false 0 1 (x := ShiftLeavitt.qWord P v.1 • r.1)
          (by rw [pow_one, sub_smul, heig, sub_self])
        rw [zero_add] at hsh
        have h0 : ShiftLeavitt.qGen P false • (ShiftLeavitt.qWord P v.1 • r.1) = 0 :=
          genEig_eq_zero_of_not_mem_range P (M := M) (N := N) (R := 1) (n := 1)
            (fun y : M => by rw [pow_one]; exact hkill y) (fun j _ => by omega) hsh
        rw [h0]
        exact Finset.sum_eq_zero fun _ _ => smul_zero _
    · -- Generator `q₁`
      change (∑ u : TreeNode m, ShiftLeavitt.qWord P u.1 •
          (treeRep P m (ShiftLeavitt.qGen P true) (treeBasis k m v) u • r).1) =
        ShiftLeavitt.qGen P true • (ShiftLeavitt.qWord P v.1 • r.1)
      rw [treeRep_qGen_basis]
      by_cases hlen : v.1.length + 1 < m
      · rw [dif_pos hlen]
        let v1 : TreeNode m := ⟨true :: v.1, hlen⟩
        have hterm : ∀ u : TreeNode m,
            ShiftLeavitt.qWord P u.1 • (treeBasis k m v1 u • r).1 =
              if u = v1 then ShiftLeavitt.qWord P (true :: v.1) • r.1 else 0 := by
          intro u
          rw [treeBasis_eval]
          by_cases hu : u = v1
          · subst hu; rw [if_pos rfl, if_pos rfl, one_smul]
          · rw [if_neg hu, if_neg hu, zero_smul]; exact smul_zero _
        rw [Finset.sum_congr rfl fun u _ => hterm u,
          Finset.sum_eq_single v1 (fun u _ hu => if_neg hu)
            (fun h => absurd (Finset.mem_univ v1) h), if_pos rfl]
        change (ShiftLeavitt.qGen P true * ShiftLeavitt.qWord P v.1) • r.1 = _
        exact mul_smul _ _ r.1
      · simp only [dif_neg hlen, Pi.zero_apply, zero_smul]
        have hv_eq : v.1.length = t.1 := by have := v.2; omega
        have heig := qWord_rootSpace_eig r v.1 (le_of_eq hv_eq)
        rw [hv_eq, Nat.sub_self, Nat.cast_zero, neg_zero] at heig
        have hsh := genEig_shift_q P true 0 1 (x := ShiftLeavitt.qWord P v.1 • r.1)
          (by rw [pow_one, sub_smul, heig, sub_self])
        rw [zero_add] at hsh
        have h0 : ShiftLeavitt.qGen P true • (ShiftLeavitt.qWord P v.1 • r.1) = 0 :=
          genEig_eq_zero_of_not_mem_range P (M := M) (N := N) (R := 1) (n := 1)
            (fun y : M => by rw [pow_one]; exact hkill y) (fun j _ => by omega) hsh
        rw [h0]
        exact Finset.sum_eq_zero fun _ _ => smul_zero _
    · -- Generator `p₀`
      change (∑ u : TreeNode m, ShiftLeavitt.qWord P u.1 •
          (treeRep P m (ShiftLeavitt.pGen P false) (treeBasis k m v) u • r).1) =
        ShiftLeavitt.pGen P false • (ShiftLeavitt.qWord P v.1 • r.1)
      have hvle : v.1.length ≤ t.1 := Nat.le_of_lt_succ v.2
      rw [treeRep_pGen_basis, pGen_qWord_rootSpace r false v.1 hvle]
      rcases v with ⟨_ | ⟨b', w⟩, hv⟩
      · refine Finset.sum_eq_zero fun u _ => ?_
        dsimp only
        rw [Pi.zero_apply, zero_smul]
        exact smul_zero _
      · dsimp only
        by_cases hb : b' = false
        · subst hb
          rw [if_pos rfl, if_pos rfl]
          let w1 : TreeNode m := ⟨w, Nat.lt_of_succ_lt hv⟩
          have hterm : ∀ u : TreeNode m,
              ShiftLeavitt.qWord P u.1 • (treeBasis k m w1 u • r).1 =
                if u = w1 then ShiftLeavitt.qWord P w • r.1 else 0 := by
            intro u
            rw [treeBasis_eval]
            by_cases hu : u = w1
            · subst hu; rw [if_pos rfl, if_pos rfl, one_smul]
            · rw [if_neg hu, if_neg hu, zero_smul]; exact smul_zero _
          rw [Finset.sum_congr rfl fun u _ => hterm u,
            Finset.sum_eq_single w1 (fun u _ hu => if_neg hu)
              (fun h => absurd (Finset.mem_univ w1) h), if_pos rfl]
        · rw [if_neg hb, if_neg hb]
          refine Finset.sum_eq_zero fun u _ => ?_
          rw [Pi.zero_apply, zero_smul]
          exact smul_zero _
    · -- Generator `p₁`
      change (∑ u : TreeNode m, ShiftLeavitt.qWord P u.1 •
          (treeRep P m (ShiftLeavitt.pGen P true) (treeBasis k m v) u • r).1) =
        ShiftLeavitt.pGen P true • (ShiftLeavitt.qWord P v.1 • r.1)
      have hvle : v.1.length ≤ t.1 := Nat.le_of_lt_succ v.2
      rw [treeRep_pGen_basis, pGen_qWord_rootSpace r true v.1 hvle]
      rcases v with ⟨_ | ⟨b', w⟩, hv⟩
      · refine Finset.sum_eq_zero fun u _ => ?_
        dsimp only
        rw [Pi.zero_apply, zero_smul]
        exact smul_zero _
      · dsimp only
        by_cases hb : b' = true
        · subst hb
          rw [if_pos rfl, if_pos rfl]
          let w1 : TreeNode m := ⟨w, Nat.lt_of_succ_lt hv⟩
          have hterm : ∀ u : TreeNode m,
              ShiftLeavitt.qWord P u.1 • (treeBasis k m w1 u • r).1 =
                if u = w1 then ShiftLeavitt.qWord P w • r.1 else 0 := by
            intro u
            rw [treeBasis_eval]
            by_cases hu : u = w1
            · subst hu; rw [if_pos rfl, if_pos rfl, one_smul]
            · rw [if_neg hu, if_neg hu, zero_smul]; exact smul_zero _
          rw [Finset.sum_congr rfl fun u _ => hterm u,
            Finset.sum_eq_single w1 (fun u _ hu => if_neg hu)
              (fun h => absurd (Finset.mem_univ w1) h), if_pos rfl]
        · rw [if_neg hb, if_neg hb]
          refine Finset.sum_eq_zero fun u _ => ?_
          rw [Pi.zero_apply, zero_smul]
          exact smul_zero _
    · -- Generator `z`
      have hrep : treeRep P m (ShiftLeavitt.z P) = treeZOp P m := by simp [treeRep]
      have hvle : v.1.length ≤ t.1 := Nat.le_of_lt_succ v.2
      rw [hrep, qWord_rootSpace_eig r v.1 hvle]
      have hidx : (v.1.length : ℤ) - ((m : ℤ) - 1) = -((t.1 - v.1.length : ℕ) : ℤ) := by omega
      have hterm : ∀ u : TreeNode m,
          ShiftLeavitt.qWord P u.1 • (treeZOp P m (treeBasis k m v) u • r).1 =
            if u = v then
              algebraMap k (ShiftLeavitt P) (P.σ (-((t.1 - v.1.length : ℕ) : ℤ))) •
                (ShiftLeavitt.qWord P v.1 • r.1) else 0 := by
        intro u
        change ShiftLeavitt.qWord P u.1 •
          ((P.σ ((u.1.length : ℤ) - ((m : ℤ) - 1)) * treeBasis k m v u) • r).1 = _
        rw [treeBasis_eval]
        by_cases hu : u = v
        · subst hu
          rw [if_pos rfl, if_pos rfl, mul_one, hidx]
          change ShiftLeavitt.qWord P u.1 • (algebraMap k (ShiftLeavitt P) _ • r.1) = _
          rw [← mul_smul, ← Algebra.commutes, mul_smul]
        · rw [if_neg hu, if_neg hu, mul_zero, zero_smul]
          exact smul_zero _
      simp_rw [hterm]; simp
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun t _ => hsingle t (f t) a

lemma treeSum_bijective {N : ℕ}
    (hkill : ∀ x : M, ShiftLeavitt.specPoly P N • x = 0) :
    Function.Bijective
      (fun f : ∀ t : Fin N, TreeIsotypic P (t.1 + 1) (RootSpace P M t.1) =>
        ∑ t : Fin N, ∑ u : TreeNode (t.1 + 1), ShiftLeavitt.qWord P u.1 • (f t u).1) := by
  let Φ : (∀ t : Fin N, TreeIsotypic P (t.1 + 1) (RootSpace P M t.1)) →+ M :=
    { toFun := fun f =>
        ∑ t : Fin N, ∑ u : TreeNode (t.1 + 1), ShiftLeavitt.qWord P u.1 • (f t u).1
      map_zero' := by
        refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun u _ => ?_
        change ShiftLeavitt.qWord P u.1 • (0 : M) = 0
        exact smul_zero _
      map_add' := fun f g => by
        simp only [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun t _ =>
          Finset.sum_congr rfl fun u _ => smul_add _ (f t u).1 (g t u).1 }
  refine ⟨?_, ?_⟩
  · -- Injectivity: separate by `z`-eigenvalue `σ(-(t₀ - |u₀|))`, then apply `rootIdem * pWord u₀`.
    intro f₁ f₂ hfg
    have hfg' : Φ f₁ = Φ f₂ := hfg
    have h0 : Φ (f₁ - f₂) = 0 := by rw [map_sub, hfg', sub_self]
    set f := f₁ - f₂
    suffices hf : f = 0 by
      exact sub_eq_zero.mp hf
    funext t₀ u₀
    apply Subtype.ext
    change (f t₀ u₀).1 = 0
    set j₀ : ℕ := t₀.1 - u₀.1.length
    have hj₀ : j₀ < N := by have := t₀.2; omega
    -- Regroup `Φ f = 0` by height `-j` (`j ∈ range N`) and extract the `-j₀` slice.
    let slice : ℤ → M := fun n =>
      ∑ t : Fin N, ∑ u : TreeNode (t.1 + 1),
        if -((t.1 - u.1.length : ℕ) : ℤ) = n then
          ShiftLeavitt.qWord P u.1 • (f t u).1 else 0
    classical
    let S : Finset ℤ := (Finset.range N).image (fun j : ℕ => -(j : ℤ))
    have hslice_eig : ∀ n ∈ S,
        ShiftLeavitt.z P • slice n = algebraMap k (ShiftLeavitt P) (P.σ n) • slice n := by
      intro n _
      simp only [slice, Finset.smul_sum]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => ?_
      by_cases hn : -((t.1 - u.1.length : ℕ) : ℤ) = n
      · simp only [if_pos hn]
        rw [qWord_rootSpace_eig (f t u) u.1 (Nat.le_of_lt_succ u.2), hn]
      · simp [hn]
    have hslice_sum : ∑ n ∈ S, slice n = 0 := by
      have htot : ∑ n ∈ S, slice n = Φ f := by
        dsimp [slice, Φ]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hmem : -((t.1 - u.1.length : ℕ) : ℤ) ∈ S :=
          Finset.mem_image.mpr ⟨t.1 - u.1.length, Finset.mem_range.mpr (by have := t.2; omega), rfl⟩
        simp [hmem]
      rw [htot, h0]
    have hmem₀ : -(j₀ : ℤ) ∈ S :=
      Finset.mem_image.mpr ⟨j₀, Finset.mem_range.mpr hj₀, rfl⟩
    have hsl₀ : slice (-(j₀ : ℤ)) = 0 :=
      let : Module k M := Module.compHom M (algebraMap k (ShiftLeavitt P))
      have : SMulCommClass (ShiftLeavitt P) k M :=
        ⟨fun a c x => by
          change a • (algebraMap k (ShiftLeavitt P) c • x) =
            algebraMap k (ShiftLeavitt P) c • (a • x)
          rw [← mul_smul, ← Algebra.commutes, mul_smul]⟩
      zEigenspace_independent P (D := k) S slice hslice_eig hslice_sum (-(j₀ : ℤ)) hmem₀
    have happ := congrArg
      (fun y => ShiftLeavitt.rootIdem P • (ShiftLeavitt.pWord P u₀.1 • y)) hsl₀
    simp only [slice, Finset.smul_sum, smul_zero] at happ
    have hterm : ∀ (t : Fin N) (u : TreeNode (t.1 + 1)),
        ShiftLeavitt.rootIdem P • (ShiftLeavitt.pWord P u₀.1 •
          (if -((t.1 - u.1.length : ℕ) : ℤ) = -(j₀ : ℤ) then
            ShiftLeavitt.qWord P u.1 • (f t u).1 else 0)) =
        if h : t = t₀ then (if h ▸ u = u₀ then (f t₀ u₀).1 else 0) else 0 := by
      intro t u
      by_cases hn : -((t.1 - u.1.length : ℕ) : ℤ) = -(j₀ : ℤ)
      · rw [if_pos hn, rootIdem_pWord_qWord_rootSpace (f t u) u₀.1 u.1 (Nat.le_of_lt_succ u.2)]
        by_cases hu : u.1 = u₀.1
        · have ht_val : t.1 = t₀.1 := by
            have h1 : u.1.length < t.1 + 1 := u.2
            have h2 : u₀.1.length < t₀.1 + 1 := u₀.2
            have hn' : t.1 - u.1.length = t₀.1 - u₀.1.length := by dsimp [j₀] at hn; omega
            rw [hu] at h1 hn'; omega
          have ht : t = t₀ := Fin.ext ht_val
          subst ht
          have hu' : u = u₀ := Subtype.ext hu
          subst hu'
          simp
        · rw [if_neg hu]
          by_cases ht : t = t₀
          · subst ht
            have hu' : u ≠ u₀ := fun h => hu (congrArg Subtype.val h)
            rw [dif_pos rfl, if_neg hu']
          · rw [dif_neg ht]
      · rw [if_neg hn, smul_zero, smul_zero]
        by_cases ht : t = t₀
        · subst ht
          have hu' : u ≠ u₀ := fun h => by subst h; exact hn rfl
          rw [dif_pos rfl, if_neg hu']
        · rw [dif_neg ht]
    simp_rw [hterm] at happ
    simpa using happ
  · -- Surjectivity: expand each `-j` eigenspace by downward induction on `j = N - 1, ..., 0`.
    have heig_mem : ∀ d : ℕ, d ≤ N → ∀ j : ℕ, N - d ≤ j → j < N →
        ∀ x : M, ShiftLeavitt.z P • x = algebraMap k (ShiftLeavitt P) (P.σ (-(j : ℤ))) • x →
          x ∈ Set.range Φ := by
      intro d
      induction d with
      | zero => intro _ j hge hj; omega
      | succ d ih =>
        intro hd j hge hj x hx
        by_cases htop : N - d ≤ j
        · exact ih (Nat.le_of_succ_le hd) j htop hj x hx
        · have hj_eq : j = N - (d + 1) := by omega
          -- Decompose `x = rootIdem • x + q₀ • (p₀ • x) + q₁ • (p₁ • x)`.
          have hdecomp : x = ShiftLeavitt.rootIdem P • x +
              ShiftLeavitt.q₀ P • (ShiftLeavitt.p₀ P • x) +
              ShiftLeavitt.q₁ P • (ShiftLeavitt.p₁ P • x) := by
            dsimp [ShiftLeavitt.rootIdem]
            simp only [sub_smul, one_smul, mul_smul]
            abel
          have hroot_mem : ShiftLeavitt.rootIdem P • x ∈ Set.range Φ := by
            have hrz : ShiftLeavitt.z P • (ShiftLeavitt.rootIdem P • x) =
                algebraMap k (ShiftLeavitt P) (P.σ (-(j : ℤ))) • (ShiftLeavitt.rootIdem P • x) := by
              rw [← mul_smul, ShiftLeavitt.z_comm_rootIdem, mul_smul, hx, ← mul_smul,
                ← Algebra.commutes, mul_smul]
            have hrr : ShiftLeavitt.rootIdem P • (ShiftLeavitt.rootIdem P • x) =
                ShiftLeavitt.rootIdem P • x := by
              rw [← mul_smul, ShiftLeavitt.rootIdem_mul_rootIdem]
            let r : RootSpace P M j := ⟨ShiftLeavitt.rootIdem P • x, hrz, hrr⟩
            let t₀ : Fin N := ⟨j, hj⟩
            let u₀ : TreeNode (j + 1) := ⟨[], Nat.succ_pos j⟩
            classical
            refine ⟨fun t u =>
              if h : t = t₀ then
                if u.1 = [] then h ▸ r else 0
              else 0, ?_⟩
            dsimp [Φ]
            have hsum_t : ∀ t : Fin N,
                (∑ u : TreeNode (t.1 + 1),
                  ShiftLeavitt.qWord P u.1 •
                    ((if h : t = t₀ then if u.1 = [] then h ▸ r else 0 else 0) :
                      RootSpace P M t.1).1) =
                if t = t₀ then r.1 else 0 := by
              intro t
              by_cases ht : t = t₀
              · subst ht
                rw [if_pos rfl]
                have hsum_u : ∀ u : TreeNode (t₀.1 + 1),
                    ShiftLeavitt.qWord P u.1 •
                      (if h : t₀ = t₀ then
                        (if u.1 = [] then (h ▸ r : RootSpace P M t₀.1) else 0)
                      else 0).1 =
                      if u = u₀ then r.1 else 0 := by
                  intro u
                  rw [dif_pos rfl]
                  by_cases hu : u.1 = []
                  · have hu' : u = u₀ := Subtype.ext hu
                    rw [if_pos hu, if_pos hu', hu]
                    change ShiftLeavitt.qWord P [] • r.1 = r.1
                    exact one_smul _ r.1
                  · have hu' : u ≠ u₀ := fun h => hu (congrArg Subtype.val h)
                    rw [if_neg hu, if_neg hu']
                    exact smul_zero _
                rw [Finset.sum_congr rfl fun u _ => hsum_u u]
                exact (Finset.sum_eq_single u₀ (fun u _ hu => if_neg hu)
                  (fun h => absurd (Finset.mem_univ u₀) h)).trans (if_pos rfl)
              · rw [if_neg ht]
                refine Finset.sum_eq_zero fun u _ => ?_
                rw [dif_neg ht]
                exact smul_zero _
            rw [Finset.sum_congr rfl fun t _ => hsum_t t]
            exact (Finset.sum_eq_single t₀ (fun t _ ht => if_neg ht)
              (fun h => absurd (Finset.mem_univ t₀) h)).trans (if_pos rfl)
          have hbranch : ∀ b : Bool,
              ShiftLeavitt.qGen P b • (ShiftLeavitt.pGen P b • x) ∈ Set.range Φ := by
            intro b
            have hp_eig :
              (ShiftLeavitt.z P - algebraMap k (ShiftLeavitt P) (P.σ (-((j + 1 : ℕ) : ℤ)))) •
                (ShiftLeavitt.pGen P b • x) = 0 := by
              have hsh := genEig_shift_p P b (-(j : ℤ)) 1 (x := x)
                (by rw [pow_one, sub_smul, hx, sub_self])
              have hidx : -(j : ℤ) - 1 = -((j + 1 : ℕ) : ℤ) := by push_cast; ring
              rwa [pow_one, hidx] at hsh
            by_cases hj1 : j + 1 < N
            · have hp_eig' : ShiftLeavitt.z P • (ShiftLeavitt.pGen P b • x) =
                  algebraMap k (ShiftLeavitt P) (P.σ (-((j + 1 : ℕ) : ℤ))) •
                    (ShiftLeavitt.pGen P b • x) :=
                sub_eq_zero.mp (by rwa [sub_smul] at hp_eig)
              obtain ⟨f, hf⟩ := ih (Nat.le_of_succ_le hd) (j + 1) (by omega) hj1 _ hp_eig'
              refine ⟨fun t => ShiftLeavitt.qGen P b • f t, ?_⟩
              dsimp [Φ] at hf ⊢
              rw [treeSum_map_smul hkill, hf]
            · have hp0 : ShiftLeavitt.pGen P b • x = 0 :=
                genEig_eq_zero_of_not_mem_range P (M := M) (N := N) (R := 1)
                  (n := -((j + 1 : ℕ) : ℤ)) (fun y : M => by rw [pow_one]; exact hkill y)
                  (fun i hi => by
                    have hiN : i < N := hi
                    have hge : N ≤ j + 1 := Nat.le_of_not_lt hj1
                    omega)
                  (by rw [pow_one]; exact hp_eig)
              rw [hp0, smul_zero]
              exact ⟨0, Φ.map_zero⟩
          have hadd_rng : ∀ {y₁ y₂ : M}, y₁ ∈ Set.range Φ → y₂ ∈ Set.range Φ →
              y₁ + y₂ ∈ Set.range Φ := by
            rintro _ _ ⟨f₁, rfl⟩ ⟨f₂, rfl⟩; exact ⟨f₁ + f₂, Φ.map_add f₁ f₂⟩
          rw [hdecomp]
          exact hadd_rng (hadd_rng hroot_mem (hbranch false)) (hbranch true)
    intro x
    obtain ⟨y, hy_eig, rfl⟩ := genEig_decomp P N 1 x (by simpa using hkill x)
    have hmem_sum : ∀ s : Finset ℕ, (∀ j ∈ s, j < N) →
        (∑ j ∈ s, y j) ∈ Set.range Φ := by
      classical
      intro s
      refine Finset.induction_on s (fun _ => ⟨0, Φ.map_zero⟩) fun j s hjs ih hs => ?_
      rw [Finset.sum_insert hjs]
      have hj : j < N := hs j (Finset.mem_insert_self j s)
      have hyj : ShiftLeavitt.z P • y j = algebraMap k (ShiftLeavitt P) (P.σ (-(j : ℤ))) • y j :=
        sub_eq_zero.mp (by
          have h1 := hy_eig j hj
          rwa [pow_one, sub_smul] at h1)
      obtain ⟨f₁, hf₁⟩ := heig_mem N le_rfl j (by omega) hj (y j) hyj
      obtain ⟨f₂, hf₂⟩ := ih (fun i hi => hs i (Finset.mem_insert_of_mem hi))
      exact ⟨f₁ + f₂, by rw [Φ.map_add, hf₁, hf₂]⟩
    exact hmem_sum (Finset.range N) fun _ hj => Finset.mem_range.mp hj

lemma treeSum_map_add {N : ℕ}
    (f g : ∀ t : Fin N, TreeIsotypic P (t.1 + 1) (RootSpace P M t.1)) :
    (∑ t : Fin N, ∑ u : TreeNode (t.1 + 1),
        ShiftLeavitt.qWord P u.1 • ((f + g) t u).1) =
      (∑ t : Fin N, ∑ u : TreeNode (t.1 + 1), ShiftLeavitt.qWord P u.1 • (f t u).1) +
      (∑ t : Fin N, ∑ u : TreeNode (t.1 + 1), ShiftLeavitt.qWord P u.1 • (g t u).1) := by
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ =>
    Finset.sum_congr rfl fun u _ => smul_add _ (f t u).1 (g t u).1

end RootSpaceAlgebra

/-- Canonical complete-binary-tree direct-sum decomposition of any `P_N(z)`-annihilated left
`ShiftLeavitt P`-module `M`:
`∏_{t : Fin N} (TreeNode (t + 1) → RootSpace P M t) ≃ₗ[ShiftLeavitt P] M`. -/
noncomputable def treeSumLinearMap {M : Type v} [AddCommGroup M]
    [Module (ShiftLeavitt P) M] {N : ℕ}
    (hkill : ∀ x : M, ShiftLeavitt.specPoly P N • x = 0) :
    (∀ t : Fin N, TreeIsotypic P (t.1 + 1) (RootSpace P M t.1)) →ₗ[ShiftLeavitt P] M where
  toFun f := ∑ t : Fin N, ∑ u : TreeNode (t.1 + 1), ShiftLeavitt.qWord P u.1 • (f t u).1
  map_add' := treeSum_map_add
  map_smul' a f := treeSum_map_smul hkill a f

/-- Canonical complete-binary-tree direct-sum decomposition of any `P_N(z)`-annihilated left
`ShiftLeavitt P`-module `M`:
`∏_{t : Fin N} (TreeNode (t + 1) → RootSpace P M t) ≃ₗ[ShiftLeavitt P] M`. -/
noncomputable def specPoly_module_linearEquiv {M : Type v} [AddCommGroup M]
    [Module (ShiftLeavitt P) M] {N : ℕ}
    (hkill : ∀ x : M, ShiftLeavitt.specPoly P N • x = 0) :
    (∀ t : Fin N, TreeIsotypic P (t.1 + 1) (RootSpace P M t.1)) ≃ₗ[ShiftLeavitt P] M :=
  LinearEquiv.ofBijective (treeSumLinearMap P hkill) (treeSum_bijective hkill)

/-- Embedding a single root vector `r : RootSpace P M t` (`t < N`) as an isomorphic copy of the
simple module `S_{t + 1}` inside `∏_{t : Fin N} TreeIsotypic P (t + 1) (RootSpace P M t)`. -/
private noncomputable def singleTreeHom {M : Type u} [AddCommGroup M] [Module (ShiftLeavitt P) M]
    {N : ℕ} (t₀ : Fin N) (r : RootSpace P M t₀.1) :
    TreeModule P (t₀.1 + 1) →ₗ[ShiftLeavitt P]
      (∀ t : Fin N, TreeIsotypic P (t.1 + 1) (RootSpace P M t.1)) where
  toFun f t u :=
    if h : t = t₀ then h ▸ (f (h ▸ u) • r) else 0
  map_add' f₁ f₂ := by
    funext t u
    by_cases h : t = t₀
    · subst h
      let f₁' : TreeSpace k (t.1 + 1) := f₁
      let f₂' : TreeSpace k (t.1 + 1) := f₂
      rw [dif_pos rfl]
      change (f₁' u + f₂' u) • r =
        (if h : t = t then h ▸ (f₁' (h ▸ u) • r) else 0) +
          (if h : t = t then h ▸ (f₂' (h ▸ u) • r) else 0)
      rw [dif_pos rfl, dif_pos rfl]
      exact add_smul (f₁' u) (f₂' u) r
    · change (if h' : t = t₀ then _ else (0 : RootSpace P M t.1)) =
        (if h' : t = t₀ then _ else 0) + (if h' : t = t₀ then _ else 0)
      simp [h]
  map_smul' a f := by
    funext t u
    by_cases h : t = t₀
    · subst h
      let f' : TreeSpace k (t.1 + 1) := f
      have hf := eq_sum_treeBasis f'
      rw [dif_pos rfl]
      let F : ∀ t₁ : Fin N, TreeIsotypic P (t₁.1 + 1) (RootSpace P M t₁.1) :=
        fun t₁ u₁ => if h : t₁ = t then h ▸ (f (h ▸ u₁) • r) else 0
      change (treeRep P (t.1 + 1) a f' u) • r = (a • F) t u
      have hrhs : (a • F) t u =
          ∑ v : TreeNode (t.1 + 1),
            treeRep P (t.1 + 1) a (treeBasis k (t.1 + 1) v) u • (f' v • r) := by
        change (∑ v : TreeNode (t.1 + 1),
            treeRep P (t.1 + 1) a (treeBasis k (t.1 + 1) v) u • F t v) = _
        refine Finset.sum_congr rfl fun v _ => ?_
        dsimp only [F]
        rw [dif_pos rfl]
      rw [hrhs]
      change (treeRep P (t.1 + 1) a f' u) • r = _
      conv_lhs => rw [hf]
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_smul]
      exact Finset.sum_congr rfl fun v _ => by rw [smul_smul, mul_comm]
    · change (if h' : t = t₀ then _ else 0) =
        ∑ v : TreeNode (t.1 + 1),
          treeRep P (t.1 + 1) a (treeBasis k (t.1 + 1) v) u • (if h' : t = t₀ then _ else 0)
      simp [h]

private lemma singleTreeHom_injective {M : Type u} [AddCommGroup M] [Module (ShiftLeavitt P) M]
    {N : ℕ} (t₀ : Fin N) {r : RootSpace P M t₀.1} (hr : r ≠ 0) :
    Function.Injective (singleTreeHom P t₀ r) := by
  intro f₁ f₂ h12
  funext u
  have hev : f₁ u • r = f₂ u • r := by
    have h0 : (if h : t₀ = t₀ then h ▸ (f₁ (h ▸ u) • r) else 0) =
        (if h : t₀ = t₀ then h ▸ (f₂ (h ▸ u) • r) else 0) :=
      congrFun (congrFun h12 t₀) u
    rwa [dif_pos rfl, dif_pos rfl] at h0
  have hsub : (f₁ u - f₂ u) • r = 0 := by rw [sub_smul, hev, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hr)

private lemma exists_linearForm_eq_one {V : Type v} [AddCommGroup V] [Module k V]
    {r : V} (hr : r ≠ 0) : ∃ π : V →ₗ[k] k, π r = 1 := by
  let line : Submodule k V := Submodule.span k ({r} : Set V)
  obtain ⟨W, hW⟩ := exists_isCompl line
  let emb : k →ₗ[k] V := LinearMap.toSpanSingleton k V r
  have hinj : Function.Injective emb := fun c₁ c₂ h => by
    have h0 : (c₁ - c₂) • r = 0 := by
      rw [sub_smul]; exact sub_eq_zero.mpr h
    exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hr)
  have hrange : LinearMap.range emb = line := by
    ext x
    simp [emb, line, Submodule.mem_span_singleton]
  let eqLine : k ≃ₗ[k] line :=
    (LinearEquiv.ofInjective emb hinj).trans (LinearEquiv.ofEq _ _ hrange)
  refine ⟨eqLine.symm.toLinearMap.comp (line.projectionOnto W hW), ?_⟩
  have h1 : eqLine 1 = ⟨r, Submodule.subset_span rfl⟩ := Subtype.ext (one_smul k r)
  rw [show r = (eqLine 1).1 from (congrArg Subtype.val h1).symm]
  change eqLine.symm (line.projectionOnto W hW (eqLine 1).1) = 1
  rw [Submodule.projectionOnto_apply_left hW (eqLine 1), eqLine.symm_apply_apply]

/-- Every `P_N(z)`-annihilated left `ShiftLeavitt P`-module is semisimple (equal to the supremum of
its simple submodules, each isomorphic to `S_m` for some `1 ≤ m ≤ N`). -/
theorem isSemisimpleModule_of_specPoly_annihilate {M : Type u} [AddCommGroup M]
    [Module (ShiftLeavitt P) M] {N : ℕ}
    (hkill : ∀ x : M, ShiftLeavitt.specPoly P N • x = 0) :
    IsSemisimpleModule (ShiftLeavitt P) M := by
  let Φ := specPoly_module_linearEquiv P hkill
  refine IsSemisimpleModule.of_sSup_simples_eq_top (eq_top_iff.mpr ?_)
  intro x _
  set f := Φ.symm x
  have hx : x = Φ f := (Φ.apply_symm_apply x).symm
  rw [hx]
  have hsingle : ∀ (t₀ : Fin N) (u₀ : TreeNode (t₀.1 + 1)),
      ShiftLeavitt.qWord P u₀.1 • (f t₀ u₀).1 ∈
        sSup { S : Submodule (ShiftLeavitt P) M | IsSimpleModule (ShiftLeavitt P) S } := by
    intro t₀ u₀
    set r := f t₀ u₀
    by_cases hr : r = 0
    · have hr0 : r.1 = 0 := congrArg Subtype.val hr
      rw [hr0, smul_zero]; exact Submodule.zero_mem _
    · let ψ : TreeModule P (t₀.1 + 1) →ₗ[ShiftLeavitt P] M :=
        Φ.toLinearMap.comp (singleTreeHom P t₀ r)
      have hinj : Function.Injective ψ :=
        Φ.injective.comp (singleTreeHom_injective P t₀ hr)
      have : IsSimpleModule (ShiftLeavitt P) (TreeModule P (t₀.1 + 1)) :=
        isSimpleModule_treeModule P (Nat.succ_pos t₀.1)
      have hsimp : IsSimpleModule (ShiftLeavitt P) (LinearMap.range ψ) :=
        IsSimpleModule.congr (LinearEquiv.ofInjective ψ hinj).symm
      refine le_sSup
        (s := { S : Submodule (ShiftLeavitt P) M | IsSimpleModule (ShiftLeavitt P) S })
        hsimp ⟨treeBasis k (t₀.1 + 1) u₀, ?_⟩
      change Φ (singleTreeHom P t₀ r (treeBasis k (t₀.1 + 1) u₀)) =
        ShiftLeavitt.qWord P u₀.1 • r.1
      dsimp [Φ, specPoly_module_linearEquiv, singleTreeHom]
      have hsum_t : ∀ t : Fin N,
          (∑ u : TreeNode (t.1 + 1),
            ShiftLeavitt.qWord P u.1 •
              ((if h : t = t₀ then
                  h ▸ (treeBasis k (t₀.1 + 1) u₀ (h ▸ u) • r)
                else 0) : RootSpace P M t.1).1) =
          if t = t₀ then ShiftLeavitt.qWord P u₀.1 • r.1 else 0 := by
        intro t
        by_cases ht : t = t₀
        · subst ht
          rw [if_pos rfl]
          have hsum_u : ∀ u : TreeNode (t.1 + 1),
              ShiftLeavitt.qWord P u.1 •
                (if h : t = t then h ▸ (treeBasis k (t.1 + 1) u₀ (h ▸ u) • r) else 0).1 =
                if u = u₀ then ShiftLeavitt.qWord P u₀.1 • r.1 else 0 := by
            intro u
            rw [dif_pos rfl, treeBasis_eval]
            by_cases hu : u = u₀
            · subst hu
              rw [if_pos rfl, if_pos rfl, one_smul]
            · rw [if_neg hu, if_neg hu, zero_smul]
              exact smul_zero _
          rw [Finset.sum_congr rfl fun u _ => hsum_u u]
          exact (Finset.sum_eq_single u₀ (fun u _ hu => if_neg hu)
            (fun h => absurd (Finset.mem_univ u₀) h)).trans (if_pos rfl)
        · rw [if_neg ht]
          refine Finset.sum_eq_zero fun u _ => ?_
          rw [dif_neg ht]
          exact smul_zero _
      change (∑ t : Fin N, ∑ u : TreeNode (t.1 + 1),
        ShiftLeavitt.qWord P u.1 •
          (if h : t = t₀ then
            h ▸ (treeBasis k (t₀.1 + 1) u₀ (h ▸ u) • r)
          else 0).1) = ShiftLeavitt.qWord P u₀.1 • r.1
      rw [Finset.sum_congr rfl fun t _ => hsum_t t]
      exact (Finset.sum_eq_single t₀ (fun t _ ht => if_neg ht)
        (fun h => absurd (Finset.mem_univ t₀) h)).trans (if_pos rfl)
  change (∑ t : Fin N, ∑ u : TreeNode (t.1 + 1),
      ShiftLeavitt.qWord P u.1 • (f t u).1) ∈ _
  exact Submodule.sum_mem _ fun t _ => Submodule.sum_mem _ fun u _ => hsingle t u

/-- Every endofinite left `ShiftLeavitt P`-module is semisimple. -/
theorem isSemisimpleModule_of_endofinite {M : Type u} [AddCommGroup M]
    [Module (ShiftLeavitt P) M] (hfl : IsFiniteLength (Module.End (ShiftLeavitt P) M) M) :
    IsSemisimpleModule (ShiftLeavitt P) M := by
  obtain ⟨N, _, hkill⟩ := specPoly_annihilate_of_endofinite P hfl
  exact isSemisimpleModule_of_specPoly_annihilate P hkill

/-- Every indecomposable `P_N(z)`-annihilated left `ShiftLeavitt P`-module is isomorphic to `S_m`
for some `1 ≤ m ≤ N`. -/
theorem exists_treeModule_equiv_of_indecomposable_specPoly {M : ModuleCat.{u} (ShiftLeavitt P)}
    (hind : IsIndecomposableModule M) {N : ℕ}
    (hkill : ∀ x : M, ShiftLeavitt.specPoly P N • x = 0) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ N ∧ Nonempty (treeModuleCat P m ≃ₗ[ShiftLeavitt P] M) := by
  let Φ := specPoly_module_linearEquiv P hkill
  have : Nontrivial M := hind.1
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : M)
  have hex : ∃ (t₀ : Fin N) (r : RootSpace P M t₀.1), r ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_ne_iff] at hall
    have hf0 : Φ.symm x₀ = 0 := funext fun t => funext fun u => hall t (Φ.symm x₀ t u)
    exact hx₀ (by rw [← Φ.apply_symm_apply x₀, hf0, map_zero])
  obtain ⟨t₀, r, hr⟩ := hex
  let ψ : TreeModule P (t₀.1 + 1) →ₗ[ShiftLeavitt P] M :=
    Φ.toLinearMap.comp (singleTreeHom P t₀ r)
  have hinj : Function.Injective ψ := Φ.injective.comp (singleTreeHom_injective P t₀ hr)
  -- Take a `k`-linear retraction `π : RootSpace P M t₀.1 →ₗ[k] k` with `π r = 1` to split `ψ`.
  obtain ⟨π, hπr⟩ := exists_linearForm_eq_one (k := k) hr
  let ret : (∀ t : Fin N, TreeIsotypic P (t.1 + 1) (RootSpace P M t.1)) →ₗ[ShiftLeavitt P]
      TreeModule P (t₀.1 + 1) :=
    { toFun := fun f u => π (f t₀ u)
      map_add' := fun f₁ f₂ => funext fun u => map_add π _ _
      map_smul' := fun a f => funext fun u => by
        change π (∑ v : TreeNode (t₀.1 + 1),
            treeRep P (t₀.1 + 1) a (treeBasis k (t₀.1 + 1) v) u • f t₀ v) =
          treeRep P (t₀.1 + 1) a (fun v => π (f t₀ v)) u
        rw [map_sum]
        conv_rhs => rw [eq_sum_treeBasis (fun v => π (f t₀ v))]
        simp [map_sum, map_smul, mul_comm] }
  have hret_single : ∀ g : TreeModule P (t₀.1 + 1), ret (singleTreeHom P t₀ r g) = g := by
    intro g
    funext u
    change π ((if h : t₀ = t₀ then h ▸ (g (h ▸ u) • r) else 0)) = g u
    simp [hπr]
  let e : Module.End (ShiftLeavitt P) M := ψ.comp (ret.comp Φ.symm.toLinearMap)
  have he_idem : e * e = e := by
    ext y
    change ψ (ret (Φ.symm (Φ (singleTreeHom P t₀ r (ret (Φ.symm y)))))) =
      ψ (ret (Φ.symm y))
    rw [Φ.symm_apply_apply, hret_single]
  have he_ne : e ≠ 0 := by
    intro he0
    let u₀ : TreeNode (t₀.1 + 1) := ⟨[], Nat.succ_pos t₀.1⟩
    let g₀ : TreeModule P (t₀.1 + 1) := treeBasis k (t₀.1 + 1) u₀
    have hg₀ : g₀ ≠ 0 := fun h => by
      have hev : treeBasis k (t₀.1 + 1) u₀ u₀ = 0 := congrFun h u₀
      rw [treeBasis_eval, if_pos rfl] at hev
      exact one_ne_zero hev
    have h1 : e (ψ g₀) = ψ g₀ := by
      change ψ (ret (Φ.symm (Φ (singleTreeHom P t₀ r g₀)))) = ψ g₀
      rw [Φ.symm_apply_apply, hret_single]
    rw [he0, LinearMap.zero_apply] at h1
    exact hg₀ (hinj (h1.symm.trans (map_zero ψ).symm))
  have he1 : e = 1 := (hind.2 e he_idem).resolve_left he_ne
  have hsurj : Function.Surjective ψ := fun y =>
    ⟨ret (Φ.symm y), LinearMap.congr_fun he1 y⟩
  exact ⟨t₀.1 + 1, Nat.succ_pos t₀.1, t₀.2, ⟨LinearEquiv.ofBijective ψ ⟨hinj, hsurj⟩⟩⟩

/-- Every finite-dimensional left `A`-module (for any `k`-algebra `A`) is automatically endofinite,
with `End_A(M)`-composition length bounded above by `finrank_k M`. -/
theorem isEndofinite_of_isFiniteDimensional {A : Type u} [Ring A] [Algebra k A]
    (M : ModuleCat.{u} A) (hfd : IsFiniteDimensional k M) :
    IsFiniteLength (Module.End A M) M := by
  let mk : Module k M := Module.compHom M (algebraMap k A)
  have : FiniteDimensional k M := hfd
  let toKSub : Submodule (Module.End A M) M →o Submodule k M :=
    { toFun := fun W =>
        { carrier := W
          zero_mem' := W.zero_mem
          add_mem' := W.add_mem
          smul_mem' := fun c {x} hx => by
            let φc : Module.End A M :=
              { toFun := fun y => algebraMap k A c • y
                map_add' := fun y₁ y₂ => smul_add _ y₁ y₂
                map_smul' := fun a y => by
                  simp only [RingHom.id_apply, ← mul_smul, Algebra.commutes] }
            exact W.smul_mem φc hx }
      monotone' := fun _ _ h => h }
  have hstrict : StrictMono toKSub := fun W₁ W₂ hlt =>
    lt_of_le_of_ne (toKSub.monotone hlt.le) fun heq =>
      hlt.ne (SetLike.ext fun x => SetLike.ext_iff.mp heq x)
  have hkGT : WellFounded ((· > ·) : Submodule k M → _ → Prop) := wellFounded_gt
  have hkLT : WellFounded ((· < ·) : Submodule k M → _ → Prop) := wellFounded_lt
  have hwfGT : WellFounded ((· > ·) : Submodule (Module.End A M) M → _ → Prop) :=
    Subrelation.wf (r := InvImage (· > ·) toKSub) (fun h => hstrict h)
      (InvImage.wf toKSub hkGT)
  have hwfLT : WellFounded ((· < ·) : Submodule (Module.End A M) M → _ → Prop) :=
    Subrelation.wf (r := InvImage (· < ·) toKSub) (fun h => hstrict h)
      (InvImage.wf toKSub hkLT)
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨isNoetherian_iff.mpr hwfGT, ⟨hwfLT.apply⟩⟩

/-- Complete classification of indecomposable endofinite left `ShiftLeavitt P`-modules: a left
`ShiftLeavitt P`-module `M` is indecomposable and endofinite if and only if `M ≅ S_m` for some
`m ≥ 1` (and `m` is then uniquely determined by `dim_k M = 2^m - 1`). -/
theorem indecomposable_endofinite_iff (M : ModuleCat.{u} (ShiftLeavitt P)) :
    (IsIndecomposableModule M ∧ IsFiniteLength (Module.End (ShiftLeavitt P) M) M) ↔
      ∃ m : ℕ, 1 ≤ m ∧ Nonempty (treeModuleCat P m ≃ₗ[ShiftLeavitt P] M) := by
  refine ⟨fun ⟨hind, hfl⟩ => ?_, ?_⟩
  · obtain ⟨N, _, hkill⟩ := specPoly_annihilate_of_endofinite P hfl
    obtain ⟨m, hm, _, heq⟩ := exists_treeModule_equiv_of_indecomposable_specPoly P hind hkill
    exact ⟨m, hm, heq⟩
  · rintro ⟨m, hm, ⟨e⟩⟩
    obtain ⟨hfd, hind⟩ := isFiniteDimensional_and_indecomposable_treeModuleCat P hm
    have hfl_m : IsFiniteLength (Module.End (ShiftLeavitt P) (treeModuleCat P m))
        (treeModuleCat P m) := isEndofinite_of_isFiniteDimensional (treeModuleCat P m) hfd
    have hfd_M : IsFiniteDimensional k M := by
      let : Module k (treeModuleCat P m) :=
        Module.compHom (treeModuleCat P m) (algebraMap k (ShiftLeavitt P))
      let : Module k M := Module.compHom M (algebraMap k (ShiftLeavitt P))
      have : FiniteDimensional k (treeModuleCat P m) := hfd
      let ek : treeModuleCat P m ≃ₗ[k] M :=
        { toFun := e.toFun, invFun := e.invFun, left_inv := e.left_inv, right_inv := e.right_inv,
          map_add' := e.map_add',
          map_smul' := fun c x => e.map_smul' (algebraMap k _ c) x }
      exact Module.Finite.equiv ek
    let _ := hfl_m
    exact ⟨isIndecomposable_of_linearEquiv e hind, isEndofinite_of_isFiniteDimensional M hfd_M⟩

/-- Main non-existence theorem: for every field `k` and every injective affine-shift datum
`P : ShiftParams k`, the finitely presented algebra `ShiftLeavitt P` admits no generic left module.
-/
theorem not_exists_genericModule_shiftLeavitt :
    ¬ ∃ M : ModuleCat.{u} (ShiftLeavitt P), IsGenericModule k M := by
  rintro ⟨M, hind, hinf, hfl⟩
  obtain ⟨m, hm, ⟨e⟩⟩ := (indecomposable_endofinite_iff P M).mp ⟨hind, hfl⟩
  obtain ⟨hfd, _⟩ := isFiniteDimensional_and_indecomposable_treeModuleCat P hm
  let : Module k (treeModuleCat P m) :=
    Module.compHom (treeModuleCat P m) (algebraMap k (ShiftLeavitt P))
  let : Module k M := Module.compHom M (algebraMap k (ShiftLeavitt P))
  have : FiniteDimensional k (treeModuleCat P m) := hfd
  let ek : treeModuleCat P m ≃ₗ[k] M :=
    { toFun := e.toFun, invFun := e.invFun, left_inv := e.left_inv, right_inv := e.right_inv,
      map_add' := e.map_add',
      map_smul' := fun c x => e.map_smul' (algebraMap k _ c) x }
  exact hinf (Module.Finite.equiv ek)

/-- Every finite-dimensional left `ShiftLeavitt P`-module is semisimple. -/
theorem isSemisimpleModule_of_isFiniteDimensional (M : ModuleCat.{u} (ShiftLeavitt P))
    (hfd : IsFiniteDimensional k M) : IsSemisimpleModule (ShiftLeavitt P) M :=
  isSemisimpleModule_of_endofinite P (isEndofinite_of_isFiniteDimensional M hfd)

/-- Extension-splitting (rigidity) theorem: every short exact sequence `0 → U → X → W → 0` of
finite-dimensional left `ShiftLeavitt P`-modules splits (`∃ r : X →ₗ[A] U, r ∘ ι = id_U`); in
particular `Ext¹_{ShiftLeavitt P}(S_m, S_{m'}) = 0` for all `m, m' ≥ 1`. -/
theorem finiteDimensional_shortExact_splits {U X : ModuleCat.{u} (ShiftLeavitt P)}
    (hX : IsFiniteDimensional k X) (ι : U →ₗ[ShiftLeavitt P] X) (hι : Function.Injective ι) :
    ∃ r : X →ₗ[ShiftLeavitt P] U, r.comp ι = LinearMap.id := by
  have : IsSemisimpleModule (ShiftLeavitt P) X := isSemisimpleModule_of_isFiniteDimensional P X hX
  obtain ⟨C, hC⟩ := exists_isCompl (LinearMap.range ι)
  let eqU : U ≃ₗ[ShiftLeavitt P] LinearMap.range ι := LinearEquiv.ofInjective ι hι
  refine ⟨eqU.symm.toLinearMap.comp ((LinearMap.range ι).projectionOnto C hC), ?_⟩
  refine LinearMap.ext fun u => ?_
  have hmem : ι u ∈ LinearMap.range ι := ⟨u, rfl⟩
  change eqU.symm ((LinearMap.range ι).projectionOnto C hC (⟨ι u, hmem⟩ : LinearMap.range ι).1) = u
  rw [Submodule.projectionOnto_apply_left hC ⟨ι u, hmem⟩]
  exact eqU.symm_apply_apply u

/-- Complete classification of finite-dimensional indecomposable left `ShiftLeavitt P`-modules: they
are precisely the binary-tree modules `S_m` (`m ≥ 1`), one in each dimension `2^m - 1` and none in
any other dimension. -/
theorem finiteDimensional_indecomposable_iff (M : ModuleCat.{u} (ShiftLeavitt P)) :
    (IsFiniteDimensional k M ∧ IsIndecomposableModule M) ↔
      ∃ m : ℕ, 1 ≤ m ∧ Nonempty (treeModuleCat P m ≃ₗ[ShiftLeavitt P] M) := by
  refine ⟨fun ⟨hfd, hind⟩ =>
    (indecomposable_endofinite_iff P M).mp ⟨hind, isEndofinite_of_isFiniteDimensional M hfd⟩, ?_⟩
  rintro ⟨m, hm, ⟨e⟩⟩
  obtain ⟨hfd, hind⟩ := isFiniteDimensional_and_indecomposable_treeModuleCat P hm
  let : Module k (treeModuleCat P m) :=
    Module.compHom (treeModuleCat P m) (algebraMap k (ShiftLeavitt P))
  let : Module k M := Module.compHom M (algebraMap k (ShiftLeavitt P))
  have : FiniteDimensional k (treeModuleCat P m) := hfd
  let ek : treeModuleCat P m ≃ₗ[k] M :=
    { toFun := e.toFun, invFun := e.invFun, left_inv := e.left_inv, right_inv := e.right_inv,
      map_add' := e.map_add',
      map_smul' := fun c x => e.map_smul' (algebraMap k _ c) x }
  exact ⟨Module.Finite.equiv ek, isIndecomposable_of_linearEquiv e hind⟩

/-- Uniqueness per dimension: any two finite-dimensional indecomposable `ShiftLeavitt P`-modules of
equal `k`-dimension are isomorphic (every dimension supports at most one isomorphism class). -/
theorem finiteDimensional_indecomposable_unique {M₁ M₂ : ModuleCat.{u} (ShiftLeavitt P)}
    (h₁ : IsFiniteDimensional k M₁ ∧ IsIndecomposableModule M₁)
    (h₂ : IsFiniteDimensional k M₂ ∧ IsIndecomposableModule M₂)
    (hdim : @Module.finrank k M₁ _ _ (Module.compHom M₁ (algebraMap k (ShiftLeavitt P))) =
      @Module.finrank k M₂ _ _ (Module.compHom M₂ (algebraMap k (ShiftLeavitt P)))) :
    Nonempty (M₁ ≃ₗ[ShiftLeavitt P] M₂) := by
  obtain ⟨m₁, hm₁, ⟨e₁⟩⟩ := (finiteDimensional_indecomposable_iff P M₁).mp h₁
  obtain ⟨m₂, hm₂, ⟨e₂⟩⟩ := (finiteDimensional_indecomposable_iff P M₂).mp h₂
  have hd₁ := finrank_eq_of_algLinearEquiv (k := k) e₁
  have hd₂ := finrank_eq_of_algLinearEquiv (k := k) e₂
  rw [treeModuleCat, finrank_compHom_eq, finrank_treeModule] at hd₁ hd₂
  have heq : 2 ^ m₁ - 1 = 2 ^ m₂ - 1 := hd₁.trans (hdim.trans hd₂.symm)
  have h1 : 1 ≤ 2 ^ m₁ := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ m₂ := Nat.one_le_two_pow
  have hpow : 2 ^ m₁ = 2 ^ m₂ := by omega
  have hm : m₁ = m₂ := Nat.pow_right_injective (by norm_num) hpow
  subst hm
  exact ⟨e₁.symm.trans e₂⟩

/-- `ShiftLeavitt P` fails strongly unbounded representation type (indeed, not a single dimension
`d : ℕ` admits even two non-isomorphic `d`-dimensional indecomposable left modules). -/
theorem not_isStronglyUnbounded_shiftLeavitt : ¬ IsStronglyUnbounded k (ShiftLeavitt P) := by
  intro hsu
  obtain ⟨d, M, hM, hne⟩ := hsu.nonempty
  obtain ⟨e⟩ := finiteDimensional_indecomposable_unique P
    ⟨(hM 0).1, (hM 0).2.1⟩ ⟨(hM 1).1, (hM 1).2.1⟩ ((hM 0).2.2.trans (hM 1).2.2.symm)
  exact (hne 0 1 (by norm_num)).false e

end EndofiniteClassification

/-! ### Section 5: Structural Ring Properties and the Left Ore-Domain Generic-Module Converse -/

section StructuralAndOre

section ShiftLeavittRingProps

variable {k : Type u} [Field k] (P : ShiftParams k)

/-- Spine element `s_j = q₀^j q₁ p₁ p₀^j ∈ ShiftLeavitt P` projecting onto depth-`(j + 1)` left
descendants of right children in every `S_m` (`m ≥ j + 2`). -/
noncomputable def spineElem (j : ℕ) : ShiftLeavitt P :=
  ShiftLeavitt.q₀ P ^ j * ShiftLeavitt.q₁ P * ShiftLeavitt.p₁ P * ShiftLeavitt.p₀ P ^ j

private def spineWord (j : ℕ) : List Bool :=
  List.replicate j false ++ [true]

private lemma length_spineWord (j : ℕ) : (spineWord j).length = j + 1 := by
  simp [spineWord]

private lemma treeRep_p0_pow_spineWord {m : ℕ} (r i : ℕ) (hri : r ≤ i) (hi : i + 1 < m) :
    treeRep P m (ShiftLeavitt.p₀ P ^ r)
        (treeBasis k m ⟨spineWord i, by rw [length_spineWord]; exact hi⟩) =
      treeBasis k m ⟨spineWord (i - r), by rw [length_spineWord]; omega⟩ := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hr : r ≤ i := Nat.le_of_succ_le hri
    rw [pow_succ', map_mul, Module.End.mul_apply, ih hr]
    change treeRep P m (ShiftLeavitt.pGen P false)
      (treeBasis k m ⟨spineWord (i - r), _⟩) = _
    have hpos : i - r = (i - (r + 1)) + 1 := by omega
    have hword : spineWord (i - r) = false :: spineWord (i - (r + 1)) := by
      simp [spineWord, hpos, List.replicate_succ]
    have hlen1 : (false :: spineWord (i - (r + 1))).length < m := by
      change (spineWord (i - (r + 1))).length + 1 < m
      rw [length_spineWord]
      have h1 : i + 1 < m := hi
      have h2 : r + 1 ≤ i := hri
      omega
    have hnode : (⟨spineWord (i - r), by rw [length_spineWord]; omega⟩ : TreeNode m) =
        ⟨false :: spineWord (i - (r + 1)), hlen1⟩ :=
      Subtype.ext hword
    rw [hnode]
    exact treeRep_pGen_basis P false ⟨false :: spineWord (i - (r + 1)), hlen1⟩

private lemma treeRep_q0_pow_basis {m : ℕ} (r : ℕ) (w : List Bool) (hw : r + w.length < m) :
    treeRep P m (ShiftLeavitt.q₀ P ^ r)
        (treeBasis k m ⟨w, by omega⟩) =
      treeBasis k m ⟨List.replicate r false ++ w, by simp; omega⟩ := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply, ih (by omega)]
    have hlen_lt : (List.replicate r false ++ w).length + 1 < m := by
      rw [List.length_append, List.length_replicate]
      exact lt_of_eq_of_lt (by omega) hw
    have hq := treeRep_qGen_basis P false
      ⟨List.replicate r false ++ w, Nat.lt_of_succ_lt hlen_lt⟩
    rw [dif_pos hlen_lt] at hq
    exact hq

private lemma treeRep_spineElem_on_spineWord (j i : ℕ) (hji : j ≤ i) :
    treeRep P (i + 2) (spineElem P j)
        (treeBasis k (i + 2) ⟨spineWord i, by rw [length_spineWord]; omega⟩) =
      if j = i then treeBasis k (i + 2) ⟨spineWord i, by rw [length_spineWord]; omega⟩
      else 0 := by
  dsimp [spineElem]
  simp only [map_mul, Module.End.mul_apply]
  rw [treeRep_p0_pow_spineWord P j i hji (by omega)]
  by_cases h : j = i
  · subst h
    rw [if_pos rfl]
    have h0lt : ([] : List Bool).length + 1 < j + 2 := Nat.succ_lt_succ (Nat.succ_pos j)
    have h0 : (⟨spineWord (j - j), by rw [length_spineWord]; omega⟩ : TreeNode (j + 2)) =
        ⟨true :: [], h0lt⟩ := Subtype.ext (by simp [spineWord])
    rw [h0]
    change treeRep P (j + 2) (ShiftLeavitt.q₀ P ^ j)
      (treeRep P (j + 2) (ShiftLeavitt.qGen P true)
        (treeRep P (j + 2) (ShiftLeavitt.pGen P true)
          (treeBasis k (j + 2) ⟨true :: [], h0lt⟩))) = _
    have hp := treeRep_pGen_basis P true (⟨true :: [], h0lt⟩ : TreeNode (j + 2))
    dsimp only at hp
    rw [if_pos rfl] at hp
    rw [hp]
    have hq := treeRep_qGen_basis P true (⟨[], Nat.lt_of_succ_lt h0lt⟩ : TreeNode (j + 2))
    have h1lt : j + [true].length < j + 2 := Nat.lt_succ_self (j + 1)
    rw [dif_pos h0lt] at hq
    rw [hq, treeRep_q0_pow_basis P j [true] h1lt]
    rfl
  · rw [if_neg h]
    have hpos : i - j = (i - j - 1) + 1 := by omega
    have hlen1 : (false :: spineWord (i - j - 1)).length < i + 2 := by
      change (spineWord (i - j - 1)).length + 1 < i + 2
      rw [length_spineWord]; omega
    have hnode : (⟨spineWord (i - j), by rw [length_spineWord]; omega⟩ : TreeNode (i + 2)) =
        ⟨false :: spineWord (i - j - 1), hlen1⟩ :=
      Subtype.ext (by
        dsimp only [spineWord]
        conv_lhs => rw [hpos]
        rw [List.replicate_succ, List.cons_append])
    rw [hnode]
    change treeRep P (i + 2) (ShiftLeavitt.q₀ P ^ j)
      (treeRep P (i + 2) (ShiftLeavitt.qGen P true)
        (treeRep P (i + 2) (ShiftLeavitt.pGen P true) _)) = 0
    have hp := treeRep_pGen_basis P true
      (⟨false :: spineWord (i - j - 1), hlen1⟩ : TreeNode (i + 2))
    dsimp only at hp
    rw [if_neg Bool.false_ne_true] at hp
    rw [hp, map_zero, map_zero]

private lemma treeRep_spineElem_apply_at_spineWord (j i : ℕ) (hji : j < i)
    (f : TreeSpace k (i + 2)) :
    treeRep P (i + 2) (spineElem P j) f
        ⟨spineWord i, by rw [length_spineWord]; omega⟩ = 0 := by
  dsimp [spineElem]
  simp only [map_mul, Module.End.mul_apply]
  set g := treeRep P (i + 2) (ShiftLeavitt.q₁ P)
    (treeRep P (i + 2) (ShiftLeavitt.p₁ P)
      (treeRep P (i + 2) (ShiftLeavitt.p₀ P ^ j) f))
  have hq0_pow : ∀ (r : ℕ) (h : TreeSpace k (i + 2)) (w : List Bool)
      (hw : (List.replicate r false ++ w).length < i + 2),
      treeRep P (i + 2) (ShiftLeavitt.q₀ P ^ r) h ⟨List.replicate r false ++ w, hw⟩ =
        h ⟨w, by rw [List.length_append, List.length_replicate] at hw; omega⟩ := by
    intro r
    induction r with
    | zero => intro h w hw; rw [pow_zero, map_one]; rfl
    | succ r ih =>
      intro h w hw
      rw [pow_succ', map_mul, Module.End.mul_apply]
      have hrep : treeRep P (i + 2) (ShiftLeavitt.q₀ P) = treeQOp k (i + 2) false :=
        ShiftLeavitt.liftAlgHom_q₀ (isTuple_treeOps P (i + 2))
      rw [hrep]
      change treeQOp k (i + 2) false (treeRep P (i + 2) (ShiftLeavitt.q₀ P ^ r) h)
        ⟨false :: (List.replicate r false ++ w), hw⟩ = _
      change treeQFun k (i + 2) false (treeRep P (i + 2) (ShiftLeavitt.q₀ P ^ r) h)
        ⟨false :: (List.replicate r false ++ w), hw⟩ = _
      exact ih h w (Nat.lt_of_succ_lt hw)
  have hsplit : spineWord i = List.replicate j false ++ spineWord (i - j) := by
    have : i = j + (i - j) := by omega
    conv_lhs => rw [spineWord, this, List.replicate_add, List.append_assoc]
    rfl
  have hnode : (⟨spineWord i, by rw [length_spineWord]; omega⟩ : TreeNode (i + 2)) =
      ⟨List.replicate j false ++ spineWord (i - j),
        by rw [List.length_append, List.length_replicate, length_spineWord]; omega⟩ :=
      Subtype.ext hsplit
  rw [hnode, hq0_pow j g (spineWord (i - j))]
  have hpos : i - j = (i - j - 1) + 1 := by omega
  have hlen2 : (false :: spineWord (i - j - 1)).length < i + 2 := by
    change (spineWord (i - j - 1)).length + 1 < i + 2
    rw [length_spineWord]; omega
  have hnode2 : (⟨spineWord (i - j), by rw [length_spineWord]; omega⟩ : TreeNode (i + 2)) =
      ⟨false :: spineWord (i - j - 1), hlen2⟩ :=
    Subtype.ext (by
      dsimp only [spineWord]
      conv_lhs => rw [hpos]
      rw [List.replicate_succ, List.cons_append])
  rw [hnode2]
  have hrep1 : treeRep P (i + 2) (ShiftLeavitt.q₁ P) = treeQOp k (i + 2) true :=
    ShiftLeavitt.liftAlgHom_q₁ (isTuple_treeOps P (i + 2))
  dsimp [g]
  rw [hrep1]
  rfl

/-- `ShiftLeavitt P` is not left Noetherian (its left ideals `∑_{j < n} A · s_j` form a strictly
ascending infinite chain). -/
theorem not_isNoetherianRing_shiftLeavitt : ¬ IsNoetherianRing (ShiftLeavitt P) := by
  classical
  intro hN
  let L : ℕ →o Ideal (ShiftLeavitt P) :=
    { toFun := fun n => Ideal.span ((Finset.range n).image (spineElem P) : Set (ShiftLeavitt P))
      monotone' := fun a b hab =>
        Ideal.span_mono
          (Finset.coe_subset.mpr (Finset.image_subset_image (Finset.range_mono hab))) }
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr hN L
  have hmem : spineElem P n ∈ L n := by
    rw [hn (n + 1) (Nat.le_succ n)]
    exact Ideal.subset_span
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_self n))))
  let uₙ : TreeNode (n + 2) := ⟨spineWord n, by rw [length_spineWord]; omega⟩
  have hzero : ∀ a ∈ L n, treeRep P (n + 2) a (treeBasis k (n + 2) uₙ) = 0 := by
    intro a ha
    refine Submodule.span_induction
      (p := fun b _ => treeRep P (n + 2) b (treeBasis k (n + 2) uₙ) = 0)
      (fun b hb => ?_) (by simp)
      (fun b₁ b₂ _ _ h₁ h₂ => by simp [map_add, h₁, h₂])
      (fun r b _ hb => by simp [map_mul, hb]) ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    have hjlt : j < n := Finset.mem_range.mp hj
    rw [treeRep_spineElem_on_spineWord P j n (le_of_lt hjlt), if_neg (ne_of_lt hjlt)]
  have hself := hzero (spineElem P n) hmem
  rw [treeRep_spineElem_on_spineWord P n n le_rfl, if_pos rfl] at hself
  have hev : treeBasis k (n + 2) uₙ uₙ = 0 := congrFun hself uₙ
  rw [treeBasis_eval, if_pos rfl] at hev
  exact one_ne_zero hev

/-- `ShiftLeavitt P` is not right Noetherian (its right ideals `∑_{j < n} s_j · A` form a strictly
ascending infinite chain). -/
theorem not_isNoetherianRing_mop_shiftLeavitt : ¬ IsNoetherianRing (ShiftLeavitt P)ᵐᵒᵖ := by
  classical
  intro hN
  let R : ℕ →o Ideal (ShiftLeavitt P)ᵐᵒᵖ :=
    { toFun := fun n => Ideal.span
        ((Finset.range n).image (fun j => MulOpposite.op (spineElem P j)) :
          Set (ShiftLeavitt P)ᵐᵒᵖ)
      monotone' := fun a b hab =>
        Ideal.span_mono
          (Finset.coe_subset.mpr (Finset.image_subset_image (Finset.range_mono hab))) }
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr hN R
  have hmem : MulOpposite.op (spineElem P n) ∈ R n := by
    rw [hn (n + 1) (Nat.le_succ n)]
    exact Ideal.subset_span
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_self n))))
  let uₙ : TreeNode (n + 2) := ⟨spineWord n, by rw [length_spineWord]; omega⟩
  have hzero : ∀ a ∈ R n, ∀ f : TreeSpace k (n + 2),
      treeRep P (n + 2) a.unop f uₙ = 0 := by
    intro a ha
    refine Submodule.span_induction
      (p := fun b _ => ∀ f : TreeSpace k (n + 2), treeRep P (n + 2) b.unop f uₙ = 0)
      (fun b hb f => ?_) (fun _ => by simp)
      (fun b₁ b₂ _ _ h₁ h₂ f => by simp [map_add, h₁ f, h₂ f])
      (fun r b _ hb f => by
        change treeRep P (n + 2) (b.unop * r.unop) f uₙ = 0
        rw [map_mul, Module.End.mul_apply]
        exact hb (treeRep P (n + 2) r.unop f)) ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    exact treeRep_spineElem_apply_at_spineWord P j n (Finset.mem_range.mp hj) f
  have hself := hzero (MulOpposite.op (spineElem P n)) hmem (treeBasis k (n + 2) uₙ)
  change treeRep P (n + 2) (spineElem P n) (treeBasis k (n + 2) uₙ) uₙ = 0 at hself
  rw [treeRep_spineElem_on_spineWord P n n le_rfl, if_pos rfl] at hself
  have hev : treeBasis k (n + 2) uₙ uₙ = 0 := hself
  rw [treeBasis_eval, if_pos rfl] at hev
  exact one_ne_zero hev

/-- The twelve defining relations `shiftLeavittRel P i` (`i : Fin 12`) in `FreeAlgebra k (Fin 5)`
are pairwise distinct, so `shiftLeavittRelSet P` has cardinality exactly `12`. -/
theorem card_shiftLeavittRelSet : (shiftLeavittRelSet P).card = 12 := by
  let Φ := FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := k) (X := Fin 5)
  let cf : FreeAlgebra k (Fin 5) → List (Fin 5) → k := fun x w =>
    (Φ x).coeff (FreeMonoid.ofList w)
  have hι : ∀ a : Fin 5, Φ (FreeAlgebra.ι k a) = MonoidAlgebra.single (FreeMonoid.of a) 1 :=
    fun a => by simp [Φ, FreeAlgebra.equivMonoidAlgebraFreeMonoid]
  have hC : ∀ c : k, Φ (algebraMap k _ c) = MonoidAlgebra.single 1 c :=
    fun c => AlgEquiv.commutes Φ c
  have hadd : ∀ x y w, cf (x + y) w = cf x w + cf y w := fun x y w => by
    simp only [cf, map_add]; rfl
  have hsub : ∀ x y w, cf (x - y) w = cf x w - cf y w := fun x y w => by
    simp only [cf, map_sub]; rfl
  have hsg : ∀ (m : FreeMonoid (Fin 5)) (c : k) (w : List (Fin 5)),
      (MonoidAlgebra.single m c).coeff (FreeMonoid.ofList w) =
        if m.toList = w then c else 0 := fun m c w => by
    classical
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : m = FreeMonoid.ofList w
    · rw [if_pos h, h, if_pos (FreeMonoid.toList_ofList w)]
    · have hne : m.toList ≠ w := fun hl =>
        h (by rw [← FreeMonoid.ofList_toList m, hl])
      rw [if_neg h, if_neg hne]
  have hc0 : ∀ c w, cf (algebraMap k _ c) w = if ([] : List (Fin 5)) = w then c else 0 :=
    fun c w => by
      rw [show cf _ w = _ from congrArg (fun z => MonoidAlgebra.coeff z _) (hC c), hsg]; rfl
  have hc1 : ∀ a w, cf (FreeAlgebra.ι k a) w = if [a] = w then 1 else 0 := fun a w => by
    rw [show cf _ w = _ from
      congrArg (fun z => MonoidAlgebra.coeff z _) (hι a), hsg]; rfl
  have hc2 : ∀ a b w, cf (FreeAlgebra.ι k a * FreeAlgebra.ι k b) w =
      if [a, b] = w then 1 else 0 := fun a b w => by
    have hm : Φ (FreeAlgebra.ι k a * FreeAlgebra.ι k b) =
        MonoidAlgebra.single (FreeMonoid.of a * FreeMonoid.of b) 1 := by
      rw [_root_.map_mul, hι, hι, MonoidAlgebra.single_mul_single, mul_one]
    rw [show cf _ w = _ from
      congrArg (fun z => MonoidAlgebra.coeff z _) hm, hsg]; rfl
  have hcm2 : ∀ a c b w, cf (FreeAlgebra.ι k a * (algebraMap k _ c * FreeAlgebra.ι k b)) w =
      if [a, b] = w then c else 0 := fun a c b w => by
    have hm : Φ (FreeAlgebra.ι k a * (algebraMap k _ c * FreeAlgebra.ι k b)) =
        MonoidAlgebra.single (FreeMonoid.of a * FreeMonoid.of b) c := by
      rw [_root_.map_mul, _root_.map_mul, hι, hC, hι, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.single_mul_single, one_mul, mul_one, one_mul]
    rw [show cf _ w = _ from
      congrArg (fun z => MonoidAlgebra.coeff z _) hm, hsg]; rfl
  have hcm1' : ∀ a c w, cf (FreeAlgebra.ι k a * algebraMap k _ c) w =
      if [a] = w then c else 0 := fun a c w => by
    have hm : Φ (FreeAlgebra.ι k a * algebraMap k _ c) =
        MonoidAlgebra.single (FreeMonoid.of a) c := by
      rw [_root_.map_mul, hι, hC, MonoidAlgebra.single_mul_single, mul_one, one_mul]
    rw [show cf _ w = _ from
      congrArg (fun z => MonoidAlgebra.coeff z _) hm, hsg]; rfl
  have hcm3 : ∀ c a b w,
      cf (algebraMap k _ c * (FreeAlgebra.ι k a * FreeAlgebra.ι k b)) w =
        if [a, b] = w then c else 0 := fun c a b w => by
    have hm : Φ (algebraMap k _ c * (FreeAlgebra.ι k a * FreeAlgebra.ι k b)) =
        MonoidAlgebra.single (FreeMonoid.of a * FreeMonoid.of b) c := by
      rw [_root_.map_mul, _root_.map_mul, hC, hι, hι, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.single_mul_single, one_mul, mul_one, mul_one]
    rw [show cf _ w = _ from
      congrArg (fun z => MonoidAlgebra.coeff z _) hm, hsg]; rfl
  have hc3 : ∀ a b d w,
      cf (FreeAlgebra.ι k a * FreeAlgebra.ι k b * FreeAlgebra.ι k d) w =
        if [a, b, d] = w then 1 else 0 := fun a b d w => by
    have hm : Φ (FreeAlgebra.ι k a * FreeAlgebra.ι k b * FreeAlgebra.ι k d) =
        MonoidAlgebra.single (FreeMonoid.of a * FreeMonoid.of b * FreeMonoid.of d) 1 := by
      rw [_root_.map_mul, _root_.map_mul, hι, hι, hι, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.single_mul_single, mul_one, mul_one]
    rw [show cf _ w = _ from
      congrArg (fun z => MonoidAlgebra.coeff z _) hm, hsg]; rfl
  let witness : Fin 12 → List (Fin 5)
    | 0 => [2, 1] | 1 => [3, 0] | 2 => [3, 1] | 3 => [0, 2, 0]
    | 4 => [2, 0, 2] | 5 => [1, 3, 1] | 6 => [3, 1, 3] | 7 => [4, 0]
    | 8 => [4, 1] | 9 => [4, 2] | 10 => [4, 3] | 11 => [4]
  have hev : ∀ (i j : Fin 12),
      cf (shiftLeavittRel P i) (witness j) =
        if i = j then (if i = 2 then -1 else 1) else 0 := by
    intro i j
    have hcalc : ∀ r : Fin 12, cf (shiftLeavittRel P r) (witness j) =
        match r with
        | 0 => if [2, 1] = witness j then 1 else 0
        | 1 => if [3, 0] = witness j then 1 else 0
        | 2 => (if [2, 0] = witness j then 1 else 0) - (if [3, 1] = witness j then 1 else 0)
        | 3 => (if [0, 2, 0] = witness j then 1 else 0) - (if [0] = witness j then 1 else 0)
        | 4 => (if [2, 0, 2] = witness j then 1 else 0) - (if [2] = witness j then 1 else 0)
        | 5 => (if [1, 3, 1] = witness j then 1 else 0) - (if [1] = witness j then 1 else 0)
        | 6 => (if [3, 1, 3] = witness j then 1 else 0) - (if [3] = witness j then 1 else 0)
        | 7 => (if [4, 0] = witness j then 1 else 0) -
            ((if [0, 4] = witness j then (P.α : k) else 0) +
              (if [0] = witness j then P.β else 0))
        | 8 => (if [4, 1] = witness j then 1 else 0) -
            ((if [1, 4] = witness j then (P.α : k) else 0) +
              (if [1] = witness j then P.β else 0))
        | 9 => (if [4, 2] = witness j then 1 else 0) -
            ((if [2, 4] = witness j then ((P.α⁻¹ : kˣ) : k) else 0) -
              (if [2] = witness j then ((P.α⁻¹ : kˣ) : k) * P.β else 0))
        | 10 => (if [4, 3] = witness j then 1 else 0) -
            ((if [3, 4] = witness j then ((P.α⁻¹ : kˣ) : k) else 0) -
              (if [3] = witness j then ((P.α⁻¹ : kˣ) : k) * P.β else 0))
        | 11 => ((if [4] = witness j then 1 else 0) -
              (if [4, 2, 0] = witness j then 1 else 0)) -
            ((if [] = witness j then P.σ 0 else 0) -
              (if [2, 0] = witness j then P.σ 0 else 0)) := by
      intro r
      fin_cases r
      · exact hc2 2 1 _
      · exact hc2 3 0 _
      · dsimp only [shiftLeavittRel]; rw [hsub, hc2, hc2]
      · dsimp only [shiftLeavittRel]; rw [hsub, hc3, hc1]
      · dsimp only [shiftLeavittRel]; rw [hsub, hc3, hc1]
      · dsimp only [shiftLeavittRel]; rw [hsub, hc3, hc1]
      · dsimp only [shiftLeavittRel]; rw [hsub, hc3, hc1]
      · dsimp only [shiftLeavittRel]; rw [mul_add, hsub, hc2, hadd, hcm2, hcm1']
      · dsimp only [shiftLeavittRel]; rw [mul_add, hsub, hc2, hadd, hcm2, hcm1']
      · dsimp only [shiftLeavittRel]
        rw [mul_sub (algebraMap k _ _), ← map_mul, mul_sub, hsub, hc2, hsub, hcm2, hcm1']
      · dsimp only [shiftLeavittRel]
        rw [mul_sub (algebraMap k _ _), ← map_mul, mul_sub, hsub, hc2, hsub, hcm2, hcm1']
      · dsimp only [shiftLeavittRel]; rw [sub_mul, mul_sub, mul_sub, mul_one, mul_one, ← mul_assoc,
          hsub, hsub, hc1, hc3, hsub, hc0, hcm3]
    rw [hcalc i]
    fin_cases i <;> fin_cases j <;> simp [witness]
  have hinj : Function.Injective (shiftLeavittRel P) := fun i j hij => by
    by_contra hne
    have h1 := hev i i
    have h2 := hev j i
    rw [hij, if_pos rfl] at h1
    rw [if_neg (Ne.symm hne)] at h2
    have h0 := h1.symm.trans h2
    by_cases hi : i = 2
    · rw [if_pos hi] at h0; exact neg_ne_zero.mpr one_ne_zero h0
    · rw [if_neg hi] at h0; exact one_ne_zero h0
  dsimp only [shiftLeavittRelSet]
  let : DecidableEq (FreeAlgebra k (Fin 5)) := Classical.decEq _
  exact (Finset.card_image_of_injective Finset.univ hinj).trans (Finset.card_fin 12)

/-- `ShiftLeavitt P` is infinite-dimensional over `k` (since it surjects onto `End_k(S_m)` of
dimension `(2^m - 1)^2` for every `m ≥ 1`). -/
theorem not_finiteDimensional_shiftLeavitt : ¬ FiniteDimensional k (ShiftLeavitt P) := by
  intro hfd
  let d := Module.finrank k (ShiftLeavitt P)
  have hsurj : Function.Surjective (treeRep P (d + 1)).toLinearMap :=
    treeRep_surjective P (Nat.succ_pos d)
  have hle : Module.finrank k (Module.End k (TreeSpace k (d + 1))) ≤ d :=
    LinearMap.finrank_le_finrank_of_surjective hsurj
  rw [Module.finrank_linearMap, finrank_treeSpace] at hle
  have hpow : d + 1 < 2 ^ (d + 1) := Nat.lt_two_pow_self
  have hge : d + 1 ≤ 2 ^ (d + 1) - 1 := by omega
  have hmul : (d + 1) * 1 ≤ (2 ^ (d + 1) - 1) * (2 ^ (d + 1) - 1) :=
    Nat.mul_le_mul hge (by omega)
  omega

/-- `ShiftLeavitt P` satisfies no nontrivial polynomial identity over `k`: if a noncommutative
polynomial `f ∈ k⟨x₁, ..., x_r⟩` vanishes under every evaluation in `ShiftLeavitt P`, then
`f = 0` (witnessed by the simultaneous surjections `ShiftLeavitt P ↠ End_k(S_m)` for all `m`). -/
theorem no_polynomial_identity_shiftLeavitt {r : ℕ} (f : FreeAlgebra k (Fin r))
    (hvanish : ∀ a : Fin r → ShiftLeavitt P, FreeAlgebra.lift k a f = 0) :
    f = 0 := by
  by_contra hf
  let g : MonoidAlgebra k (FreeMonoid (Fin r)) := FreeAlgebra.equivMonoidAlgebraFreeMonoid f
  have hg : g ≠ 0 := fun h0 => hf (FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective
    (h0.trans (map_zero _).symm))
  have hex_w : ∃ w : FreeMonoid (Fin r), g.coeff w ≠ 0 := by
    by_contra hall
    apply hg
    exact MonoidAlgebra.coeff_injective (Finsupp.ext fun w => not_not.mp fun hw => hall ⟨w, hw⟩)
  obtain ⟨w₀, hw₀⟩ := hex_w
  let d : ℕ := w₀.toList.length
  let W := { w : List (Fin r) // w.length ≤ d }
  have hWinj : Function.Injective (fun (u : W) (j : Fin d) => u.1[j.1]?) := by
    intro u₁ u₂ h
    apply Subtype.ext
    refine List.ext_getElem? fun n => ?_
    by_cases hn : n < d
    · exact congrFun h ⟨n, hn⟩
    · rw [List.getElem?_eq_none (u₁.2.trans (Nat.le_of_not_lt hn)),
        List.getElem?_eq_none (u₂.2.trans (Nat.le_of_not_lt hn))]
  let : Fintype W := Fintype.ofInjective _ hWinj
  classical
  -- Left-concatenation operators on the truncated word space `W → k`.
  let L : Fin r → Module.End k (W → k) := fun i =>
    { toFun := fun h u =>
        match h_eq : u.1 with
        | [] => 0
        | j :: v =>
          if i = j then
            h ⟨v, Nat.le_of_succ_le (by simpa [h_eq] using u.2)⟩
          else 0
      map_add' := fun h₁ h₂ => by
        funext u
        rcases u with ⟨_ | ⟨j, v⟩, hu⟩
        · simp
        · by_cases hij : i = j <;> simp [hij]
      map_smul' := fun c h => by
        funext u
        rcases u with ⟨_ | ⟨j, v⟩, hu⟩
        · simp
        · by_cases hij : i = j <;> simp [hij] }
  let u_nil : W := ⟨[], Nat.zero_le d⟩
  let u₀ : W := ⟨w₀.toList, le_rfl⟩
  let δ₀ : W → k := Pi.single u_nil 1
  have hword : ∀ (w : List (Fin r)) (u : W),
      ((w.map L).prod δ₀) u = if u.1 = w then 1 else 0 := by
    intro w
    induction w with
    | nil =>
      intro u
      simp only [List.map_nil, List.prod_nil, Module.End.one_apply, δ₀, Pi.single_apply]
      by_cases h : u = u_nil
      · subst h; simp [u_nil]
      · have hne : u.1 ≠ [] := fun h0 => h (Subtype.ext h0)
        simp [h, hne]
    | cons i w ih =>
      intro u
      simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
      rcases u with ⟨_ | ⟨j, v⟩, hu⟩
      · simp [L]
      · change (if i = j then (w.map L).prod δ₀ ⟨v, Nat.le_of_succ_le hu⟩ else 0) =
          if j :: v = i :: w then 1 else 0
        by_cases hij : i = j
        · subst hij
          rw [if_pos rfl, ih]
          simp
        · have hne : j :: v ≠ i :: w := fun h => hij (List.cons.inj h).1.symm
          rw [if_neg hij, if_neg hne]
  -- Evaluate `FreeAlgebra.lift k L f` at `δ₀` and index `u₀` to recover `g.coeff w₀`.
  let ψ : MonoidAlgebra k (FreeMonoid (Fin r)) →ₐ[k] Module.End k (W → k) :=
    MonoidAlgebra.liftNCAlgHom (Algebra.ofId k (Module.End k (W → k)))
      (FreeMonoid.lift L) (fun _ _ => Algebra.commutes _ _)
  have hlift_eq : FreeAlgebra.lift k L =
      ψ.comp FreeAlgebra.equivMonoidAlgebraFreeMonoid.toAlgHom :=
    FreeAlgebra.hom_ext (funext fun i => by
      change (FreeAlgebra.lift k L) (FreeAlgebra.ι k i) =
        ψ (FreeAlgebra.equivMonoidAlgebraFreeMonoid (FreeAlgebra.ι k i))
      rw [FreeAlgebra.lift_ι_apply]
      have hι : FreeAlgebra.equivMonoidAlgebraFreeMonoid (FreeAlgebra.ι k i) =
          MonoidAlgebra.single (FreeMonoid.of i) (1 : k) := by
        simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid]
      rw [hι]
      change _ = MonoidAlgebra.liftNC _ _ (MonoidAlgebra.single (FreeMonoid.of i) (1 : k))
      rw [MonoidAlgebra.liftNC_single]
      change _ = (Algebra.ofId k (Module.End k (W → k))) 1 *
        (FreeMonoid.lift L) (FreeMonoid.of i)
      rw [map_one, one_mul, FreeMonoid.lift_eval_of])
  have heval : (FreeAlgebra.lift k L f) δ₀ u₀ = g.coeff w₀ := by
    have hfg : FreeAlgebra.lift k L f = ψ g := congrFun (congrArg DFunLike.coe hlift_eq) f
    rw [hfg]
    have hψg : ψ g = ∑ w ∈ g.coeff.support,
        algebraMap k (Module.End k (W → k)) (g.coeff w) * FreeMonoid.lift L w := rfl
    rw [hψg]
    have hsum_apply : ∀ (s : Finset (FreeMonoid (Fin r)))
        (F : FreeMonoid (Fin r) → Module.End k (W → k)),
        (∑ w ∈ s, F w) δ₀ u₀ = ∑ w ∈ s, (F w) δ₀ u₀ := by
      intro s F
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, LinearMap.add_apply,
          Pi.add_apply, ih]
    rw [hsum_apply]
    have hterm : ∀ w : FreeMonoid (Fin r),
        ((algebraMap k (Module.End k (W → k)) (g.coeff w)) * FreeMonoid.lift L w) δ₀ u₀ =
          if w = w₀ then g.coeff w₀ else 0 := by
      intro w
      have hfm : FreeMonoid.lift L w = (w.toList.map L).prod := by
        conv_lhs => rw [← FreeMonoid.ofList_toList w]
        induction w.toList with
        | nil => rfl
        | cons a tl ih =>
          rw [FreeMonoid.ofList_cons, map_mul, FreeMonoid.lift_eval_of, List.map_cons,
            List.prod_cons, ih]
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, LinearMap.smul_apply,
        Pi.smul_apply, smul_eq_mul, hfm, hword]
      by_cases hw : w = w₀
      · subst hw; simp [u₀]
      · have hne : w₀.toList ≠ w.toList := fun h =>
          hw (by rw [← FreeMonoid.ofList_toList w, ← FreeMonoid.ofList_toList w₀, h])
        simp [u₀, hw, hne]
    simp_rw [hterm]
    by_cases hmem : w₀ ∈ g.coeff.support
    · simp [hmem]
    · exact absurd (Finsupp.notMem_support_iff.mp hmem) hw₀
  -- Embed `W → k` as a direct summand of `TreeSpace k m` with `Fintype.card W ≤ 2^m - 1`.
  let m : ℕ := Fintype.card W + 1
  have hcard_le : Fintype.card W ≤ Fintype.card (TreeNode m) := by
    rw [card_treeNode]
    have : m < 2 ^ m := Nat.lt_two_pow_self
    dsimp only [m] at this ⊢; omega
  let eW := Fintype.equivFin W
  let eT := Fintype.equivFin (TreeNode m)
  let ι : W → TreeNode m := fun u => eT.symm (Fin.castLE hcard_le (eW u))
  have hι : Function.Injective ι := fun u₁ u₂ h =>
    eW.injective (Fin.castLE_injective hcard_le (eT.symm.injective h))
  let res : TreeSpace k m →ₗ[k] (W → k) :=
    { toFun := fun F u => F (ι u)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let sec : (W → k) →ₗ[k] TreeSpace k m :=
    { toFun := fun h x => if hx : ∃ u : W, ι u = x then h hx.choose else 0
      map_add' := fun h₁ h₂ => by
        funext x; by_cases hx : ∃ u, ι u = x <;> simp [hx]
      map_smul' := fun c h => by
        funext x; by_cases hx : ∃ u, ι u = x <;> simp [hx] }
  have hres_sec : ∀ h : W → k, res (sec h) = h := fun h => by
    funext u
    have hex : ∃ u' : W, ι u' = ι u := ⟨u, rfl⟩
    change (if hx : ∃ u' : W, ι u' = ι u then h hx.choose else 0) = h u
    rw [dif_pos hex, hι hex.choose_spec]
  let T : Fin r → Module.End k (TreeSpace k m) := fun i => sec.comp ((L i).comp res)
  have hconj : ∀ (p : FreeAlgebra k (Fin r)) (F : TreeSpace k m),
      res (FreeAlgebra.lift k T p F) = FreeAlgebra.lift k L p (res F) := fun p =>
    FreeAlgebra.induction k (Fin r)
      (motive := fun q => ∀ F : TreeSpace k m,
        res (FreeAlgebra.lift k T q F) = FreeAlgebra.lift k L q (res F))
      (fun c F => by simp [Algebra.algebraMap_eq_smul_one])
      (fun i F => by simp [T, hres_sec])
      (fun q₁ q₂ ih₁ ih₂ F => by
        simp only [_root_.map_mul, Module.End.mul_apply, ih₁, ih₂])
      (fun q₁ q₂ ih₁ ih₂ F => by
        simp only [map_add, LinearMap.add_apply, ih₁, ih₂]) p
  choose a ha using fun i : Fin r => treeRep_surjective P (Nat.succ_pos _) (T i)
  have hrep_lift : (treeRep P m).comp (FreeAlgebra.lift k a) = FreeAlgebra.lift k T :=
    FreeAlgebra.hom_ext (funext fun i => by
      change treeRep P m ((FreeAlgebra.lift k a) (FreeAlgebra.ι k i)) =
        (FreeAlgebra.lift k T) (FreeAlgebra.ι k i)
      rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, ha])
  have hT0 : FreeAlgebra.lift k T f = 0 := by
    rw [← hrep_lift, AlgHom.comp_apply, hvanish a, map_zero]
  have h0 : (FreeAlgebra.lift k L f) δ₀ u₀ = 0 := by
    rw [← hres_sec δ₀, ← hconj f (sec δ₀), hT0]
    simp
  exact hw₀ (heval.symm.trans h0)

/-! #### Exact endolength classification and sharp `2^m - 1` endolength formula -/

/-- Exact endolength of each binary-tree simple module `S_m` (`m ≥ 1`): `TreeModule P m` admits an
`End_{ShiftLeavitt P}(S_m)`-composition series of length `2^m - 1`, and every such composition
series from `⊥` to `⊤` has length `2^m - 1`. -/
theorem endCompositionSeries_treeModule {m : ℕ} (hm : 1 ≤ m) :
    (∃ cs : CompositionSeries
        (Submodule (Module.End (ShiftLeavitt P) (TreeModule P m)) (TreeModule P m)),
        cs.head = ⊥ ∧ cs.last = ⊤ ∧ cs.length = 2 ^ m - 1) ∧
    (∀ cs : CompositionSeries
        (Submodule (Module.End (ShiftLeavitt P) (TreeModule P m)) (TreeModule P m)),
        cs.head = ⊥ → cs.last = ⊤ → cs.length = 2 ^ m - 1) := by
  classical
  let E := Module.End (ShiftLeavitt P) (TreeModule P m)
  -- Lattice isomorphism between `k`-submodules of `TreeSpace k m` and `E`-submodules of `S_m`.
  let toESub : Submodule k (TreeSpace k m) ≃o Submodule E (TreeModule P m) :=
    { toFun := fun U =>
        { carrier := (U : Set (TreeSpace k m))
          zero_mem' := U.zero_mem
          add_mem' := U.add_mem
          smul_mem' := fun φ {x} hx => by
            obtain ⟨c, hc⟩ := treeModule_end_eq_smul P hm φ
            change (φ x : TreeSpace k m) ∈ U
            rw [hc x]
            exact U.smul_mem c hx }
      invFun := fun V =>
        { carrier := (V : Set (TreeModule P m))
          zero_mem' := V.zero_mem
          add_mem' := V.add_mem
          smul_mem' := fun c {x} hx => by
            let φ : E := Algebra.ofId k E c
            have hmem : φ x ∈ V := V.smul_mem φ hx
            have hφx : φ x = c • x := by
              change ((c • (1 : E)) x) = c • x
              rfl
            rwa [hφx] at hmem }
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  set d := 2 ^ m - 1
  let e : Fin d ≃ TreeNode m := (Fintype.equivFinOfCardEq (card_treeNode m)).symm
  let W : Fin (d + 1) → Submodule k (TreeSpace k m) := fun j =>
    Submodule.span k ((Finset.univ.filter (fun i : Fin d => i.1 < j.1)).image
      (fun i => treeBasis k m (e i)) : Set (TreeSpace k m))
  have hfr : ∀ j : Fin (d + 1), Module.finrank k (W j) = j.1 := by
    intro j
    let S : Finset (Fin d) := Finset.univ.filter (fun i : Fin d => i.1 < j.1)
    have hcardS : S.card = j.1 := by
      have : S = (Finset.range j.1).attach.image
          (fun x => (⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) (Nat.le_of_lt_succ j.2)⟩ :
            Fin d)) := by
        ext i
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach]
        refine ⟨fun hi => ⟨⟨i.1, Finset.mem_range.mpr hi⟩, rfl⟩, ?_⟩
        rintro ⟨⟨x, hx⟩, rfl⟩
        exact Finset.mem_range.mp hx
      rw [this, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Finset.card_range]
    have hli : LinearIndependent k (fun i : S => treeBasis k m (e i.1)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hev : (∑ a : S, c a • treeBasis k m (e a.1)) (e i.1) = 0 := congrFun hc (e i.1)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, treeBasis_eval,
        e.injective.eq_iff, mul_ite, mul_one, mul_zero] at hev
      rwa [Finset.sum_eq_single i (fun a _ hai => if_neg (fun h => hai (Subtype.ext h.symm)))
        (fun h => absurd (Finset.mem_univ i) h), if_pos rfl] at hev
    have himg : (S.image (fun i => treeBasis k m (e i)) : Set (TreeSpace k m)) =
        Set.range (fun i : S => treeBasis k m (e i.1)) := by
      ext x
      simp only [Finset.mem_coe, Finset.mem_image, Set.mem_range, Subtype.exists]
      exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩⟩
    change Module.finrank k (Submodule.span k (S.image (fun i => treeBasis k m (e i)) :
      Set (TreeSpace k m))) = j.1
    rw [himg, finrank_span_eq_card hli, Fintype.card_coe, hcardS]
  have hcov : ∀ j : Fin d, toESub (W j.castSucc) ⋖ toESub (W j.succ) := by
    intro j
    have hle : W j.castSucc ≤ W j.succ :=
      Submodule.span_mono (Finset.coe_subset.mpr (Finset.image_subset_image
        (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i,
          Nat.lt_succ_of_lt (Finset.mem_filter.mp hi).2⟩)))
    have hlt : W j.castSucc < W j.succ := lt_of_le_of_ne hle fun heq => by
      have h1 : Module.finrank k (W j.castSucc) = Module.finrank k (W j.succ) := by rw [heq]
      rw [hfr j.castSucc, hfr j.succ] at h1
      exact Nat.ne_of_lt (Nat.lt_succ_self j.1) h1
    refine ⟨toESub.lt_iff_lt.mpr hlt, fun V h₁ h₂ => ?_⟩
    let U := toESub.symm V
    have hU₁ : W j.castSucc < U := by simpa [U] using toESub.symm.lt_iff_lt.mpr h₁
    have hU₂ : U < W j.succ := by simpa [U] using toESub.symm.lt_iff_lt.mpr h₂
    have hf₁ : j.1 < Module.finrank k U := by
      have hlt1 := Submodule.finrank_lt_finrank_of_lt hU₁
      rwa [hfr j.castSucc] at hlt1
    have hf₂ : Module.finrank k U < j.1 + 1 := by
      change Module.finrank k U < (j.succ).1
      rw [← hfr j.succ]
      exact Submodule.finrank_lt_finrank_of_lt hU₂
    omega
  let cs₀ : CompositionSeries (Submodule E (TreeModule P m)) :=
    { length := d
      toFun := fun j => toESub (W j)
      step := hcov }
  have hhead₀ : cs₀.head = ⊥ := by
    apply toESub.symm.injective
    have : toESub.symm cs₀.head = W 0 := toESub.symm_apply_apply (W 0)
    rw [this]
    exact Submodule.finrank_eq_zero.mp (hfr 0)
  have hlast₀ : cs₀.last = ⊤ := by
    apply toESub.symm.injective
    have : toESub.symm cs₀.last = W (Fin.last d) := toESub.symm_apply_apply (W (Fin.last d))
    rw [this]
    exact Submodule.eq_top_of_finrank_eq ((hfr (Fin.last d)).trans (finrank_treeSpace k m).symm)
  refine ⟨⟨cs₀, hhead₀, hlast₀, rfl⟩, fun cs hhead hlast => ?_⟩
  have hle1 : cs₀.length ≤ cs.length :=
    strict_chain_length_le_compositionSeries cs hhead hlast cs₀ cs₀.strictMono
  have hle2 : cs.length ≤ cs₀.length :=
    strict_chain_length_le_compositionSeries cs₀ hhead₀ hlast₀ cs cs.strictMono
  exact le_antisymm hle2 hle1

/-- Complete characterization of ALL endofinite left `ShiftLeavitt P`-modules (including modules of
arbitrary infinite `k`-dimension): a left `ShiftLeavitt P`-module `M` has finite length over its
endomorphism ring `End_{ShiftLeavitt P}(M)` if and only if `M` is annihilated by some spectral
polynomial `P_N(z) = ∏_{j < N} (z - σ(-j))` (equivalently, `M` is a direct sum of arbitrary
cardinalities of copies chosen from a finite subset `{S_1, ..., S_N}` of the binary-tree simples),
with exact endolength `∑_{t < N, Nontrivial (RootSpace P M t)} (2^(t + 1) - 1)`. -/
theorem isEndofinite_iff_exists_specPoly_annihilate {M : Type v} [AddCommGroup M]
    [Module (ShiftLeavitt P) M] :
    IsFiniteLength (Module.End (ShiftLeavitt P) M) M ↔
      ∃ N : ℕ, ∀ x : M, ShiftLeavitt.specPoly P N • x = 0 := by
  refine ⟨fun hfl => ?_, fun ⟨N, hkill⟩ => ?_⟩
  · obtain ⟨N, _, hkill⟩ := specPoly_annihilate_of_endofinite P hfl
    exact ⟨N, hkill⟩
  · -- Construct an explicit `End_A(M)`-composition series across all active `(t, u)` blocks.
    classical
    let E := Module.End (ShiftLeavitt P) M
    let e := specPoly_module_linearEquiv P (M := M) (N := N) hkill
    let Pair := { p : Σ t : Fin N, TreeNode (t.1 + 1) // Nontrivial (RootSpace P M p.1.1) }
    let d := Fintype.card Pair
    let enum : Fin d ≃ Pair := (Fintype.equivFin Pair).symm
    let W : Fin (d + 1) → Submodule E M := fun j =>
      { carrier := { x : M | ∀ i : Fin d, j.1 ≤ i.1 →
          (e.symm x) (enum i).1.1 (enum i).1.2 = 0 }
        zero_mem' := fun i _ => by
          change (e.symm 0) (enum i).1.1 (enum i).1.2 = 0
          rw [map_zero]; rfl
        add_mem' := fun {x y} hx hy i hi => by
          change (e.symm (x + y)) (enum i).1.1 (enum i).1.2 = 0
          rw [map_add]
          change (e.symm x) (enum i).1.1 (enum i).1.2 +
            (e.symm y) (enum i).1.1 (enum i).1.2 = 0
          rw [hx i hi, hy i hi, add_zero]
        smul_mem' := fun φ {x} hx i hi => by
          -- Every `φ ∈ End_A(M)` acts diagonally on each `(t, u)` coordinate via its restriction
          -- to `RootSpace P M t`!
          set t := (enum i).1.1
          set u := (enum i).1.2
          have hφ_root : ∀ (s : Fin N) (r : RootSpace P M s.1),
              ShiftLeavitt.z P • φ r.1 =
                algebraMap k (ShiftLeavitt P) (P.σ (-(s.1 : ℤ))) • φ r.1 ∧
              ShiftLeavitt.rootIdem P • φ r.1 = φ r.1 := fun s r =>
            ⟨by rw [← map_smul, r.2.1, map_smul], by rw [← map_smul, r.2.2]⟩
          let φF : (∀ s : Fin N, TreeIsotypic P (s.1 + 1) (RootSpace P M s.1)) →
              (∀ s : Fin N, TreeIsotypic P (s.1 + 1) (RootSpace P M s.1)) :=
            fun g s v => ⟨φ (g s v).1, hφ_root s (g s v)⟩
          have heφ : e (φF (e.symm x)) = φ x := by
            have hx_eq : e (e.symm x) = x := e.apply_symm_apply x
            conv_rhs => rw [← hx_eq]
            change (∑ s : Fin N, ∑ v : TreeNode (s.1 + 1),
              ShiftLeavitt.qWord P v.1 • φ (e.symm x s v).1) =
              φ (∑ s : Fin N, ∑ v : TreeNode (s.1 + 1),
                ShiftLeavitt.qWord P v.1 • (e.symm x s v).1)
            simp [map_sum, map_smul]
          have hsymm : e.symm (φ x) = φF (e.symm x) :=
            e.injective (by rw [e.apply_symm_apply, heφ])
          change (e.symm (φ x)) t u = 0
          rw [hsymm]
          apply Subtype.ext
          change φ (e.symm x t u).1 = 0
          have hx0 : ((e.symm x) t u).1 = 0 := congrArg Subtype.val (hx i hi)
          rw [hx0]
          exact map_zero φ }
    -- Construct a diagonal endomorphism in `End_A(M)` from any `ψ : RootSpace t →ₗ[k] RootSpace t`.
    have hdiag_end : ∀ (t : Fin N) (ψ : RootSpace P M t.1 →ₗ[k] RootSpace P M t.1),
        ∃ φ : E, ∀ g : ∀ s : Fin N, TreeIsotypic P (s.1 + 1) (RootSpace P M s.1),
          e.symm (φ (e g)) = fun s v =>
            if h : s = t then h ▸ ψ (h ▸ g s v) else 0 := by
      intro t ψ
      let Ψ : (∀ s : Fin N, TreeIsotypic P (s.1 + 1) (RootSpace P M s.1)) →ₗ[ShiftLeavitt P]
          (∀ s : Fin N, TreeIsotypic P (s.1 + 1) (RootSpace P M s.1)) :=
        { toFun := fun g s v => if h : s = t then h ▸ ψ (h ▸ g s v) else 0
          map_add' := fun g₁ g₂ => by
            funext s v
            by_cases h : s = t
            · subst h
              rw [dif_pos rfl]
              change ψ (g₁ s v + g₂ s v) =
                (if h : s = s then h ▸ ψ (h ▸ g₁ s v) else 0) +
                  (if h : s = s then h ▸ ψ (h ▸ g₂ s v) else 0)
              rw [dif_pos rfl, dif_pos rfl]
              exact map_add ψ (g₁ s v) (g₂ s v)
            · rw [dif_neg h]
              change (0 : RootSpace P M s.1) =
                (if h' : s = t then h' ▸ ψ (h' ▸ g₁ s v) else 0) +
                  (if h' : s = t then h' ▸ ψ (h' ▸ g₂ s v) else 0)
              rw [dif_neg h, dif_neg h, add_zero]
          map_smul' := fun a g => by
            funext s v
            by_cases h : s = t
            · subst h
              rw [dif_pos rfl]
              let G : ∀ s₁ : Fin N, TreeIsotypic P (s₁.1 + 1) (RootSpace P M s₁.1) :=
                fun s₁ v₁ => if h : s₁ = s then h ▸ ψ (h ▸ g s₁ v₁) else 0
              change ψ ((a • g s) v) = (a • G) s v
              have hrhs : (a • G) s v =
                  ∑ w : TreeNode (s.1 + 1),
                    treeRep P (s.1 + 1) a (treeBasis k (s.1 + 1) w) v • ψ (g s w) := by
                change (∑ w : TreeNode (s.1 + 1),
                    treeRep P (s.1 + 1) a (treeBasis k (s.1 + 1) w) v • G s w) = _
                refine Finset.sum_congr rfl fun w _ => ?_
                dsimp only [G]
                rw [dif_pos rfl]
              rw [hrhs]
              change ψ (∑ w : TreeNode (s.1 + 1),
                treeRep P (s.1 + 1) a (treeBasis k (s.1 + 1) w) v • g s w) = _
              simp only [map_sum, map_smul]
            · rw [dif_neg h]
              change (0 : RootSpace P M s.1) =
                ∑ w : TreeNode (s.1 + 1),
                  treeRep P (s.1 + 1) a (treeBasis k (s.1 + 1) w) v •
                    (if h' : s = t then h' ▸ ψ (h' ▸ g s w) else 0 : RootSpace P M s.1)
              refine (Finset.sum_eq_zero fun w _ => ?_).symm
              rw [dif_neg h, smul_zero] }
      refine ⟨e.toLinearMap.comp (Ψ.comp e.symm.toLinearMap), fun g => ?_⟩
      change e.symm (e (Ψ (e.symm (e g)))) = _
      rw [e.symm_apply_apply, e.symm_apply_apply]
      rfl
    have hcov : ∀ j : Fin d, W j.castSucc ⋖ W j.succ := by
      intro j
      set t := (enum j).1.1
      set u := (enum j).1.2
      have : Nontrivial (RootSpace P M t.1) := (enum j).2
      obtain ⟨r₀, hr₀⟩ := exists_ne (0 : RootSpace P M t.1)
      have hle : W j.castSucc ≤ W j.succ := fun x hx i hi => hx i (Nat.le_of_succ_le hi)
      let mkSingle : RootSpace P M t.1 → M := fun r =>
        e (fun s v => if h : s = t then (if v.1 = u.1 then h ▸ r else 0) else 0)
      have hpair_val_ne : ∀ {p₁ p₂ : Σ s : Fin N, TreeNode (s.1 + 1)},
          p₁ ≠ p₂ → p₁.1 = p₂.1 → p₁.2.1 ≠ p₂.2.1 := by
        rintro ⟨s₁, v₁⟩ ⟨s₂, v₂⟩ hpne hs
        dsimp only at hs ⊢
        subst hs
        exact fun hv => hpne (by rw [Subtype.ext hv])
      have hmk_coord : ∀ (r : RootSpace P M t.1) (s : Fin N) (v : TreeNode (s.1 + 1)),
          e.symm (mkSingle r) s v =
            if h : s = t then (if v.1 = u.1 then h ▸ r else 0) else 0 := fun r s v =>
        congrFun (congrFun (e.symm_apply_apply _) s) v
      have hmk_mem : ∀ r : RootSpace P M t.1, mkSingle r ∈ W j.succ := by
        intro r i hi
        rw [hmk_coord]
        have hij : i ≠ j := fun h => by subst h; exact Nat.lt_irrefl i.1 hi
        have hpne : (enum i).1 ≠ (enum j).1 := fun h => hij (enum.injective (Subtype.ext h))
        by_cases h : (enum i).1.1 = t
        · rw [dif_pos h, if_neg (hpair_val_ne hpne h)]
        · rw [dif_neg h]
      have hmk_not : mkSingle r₀ ∉ W j.castSucc := fun hmem => by
        have := hmem j le_rfl
        rw [hmk_coord, dif_pos rfl, if_pos rfl] at this
        exact hr₀ this
      have hlt : W j.castSucc < W j.succ :=
        lt_of_le_of_ne hle fun heq => hmk_not (heq ▸ hmk_mem r₀)
      refine ⟨hlt, fun U h₁ h₂ => ?_⟩
      -- Pick `y ∈ U \ W j.castSucc`, so `r_y := e.symm y t u ≠ 0`; transitivity of `End_k(R_t)`
      -- produces `U = W j.succ`, contradicting `U < W j.succ`.
      have hex_y : ∃ y ∈ U, y ∉ W j.castSucc := by
        by_contra hall
        exact ne_of_lt h₁ (le_antisymm h₁.le fun y hy => not_not.mp fun hny => hall ⟨y, hy, hny⟩)
      obtain ⟨y, hyU, hyNot⟩ := hex_y
      have hySucc : y ∈ W j.succ := h₂.le hyU
      let r_y : RootSpace P M t.1 := e.symm y t u
      have hry : r_y ≠ 0 := by
        intro h0
        apply hyNot
        intro i hi
        by_cases hij : i = j
        · subst hij; exact h0
        · exact hySucc i (Nat.succ_le_of_lt (lt_of_le_of_ne hi (Ne.symm (Fin.val_ne_of_ne hij))))
      -- Build a `k`-linear functional `π : RootSpace P M t.1 →ₗ[k] k` with `π r_y = 1`.
      obtain ⟨π, hπ⟩ := exists_linearForm_eq_one (k := k) hry
      have hmk_in_U : ∀ r : RootSpace P M t.1, mkSingle r ∈ U := by
        intro r
        let ψ : RootSpace P M t.1 →ₗ[k] RootSpace P M t.1 :=
          { toFun := fun z => π z • r
            map_add' := fun z₁ z₂ => by rw [map_add, add_smul]
            map_smul' := fun c z => by simp [mul_smul] }
        obtain ⟨φ, hφ⟩ := hdiag_end t ψ
        have hφy : φ y ∈ U := U.smul_mem φ hyU
        have hdiff : mkSingle r - φ y ∈ W j.castSucc := by
          intro i hi
          rw [map_sub]
          change e.symm (mkSingle r) (enum i).1.1 (enum i).1.2 -
            e.symm (φ y) (enum i).1.1 (enum i).1.2 = 0
          have hφ_coord : e.symm (φ y) (enum i).1.1 (enum i).1.2 =
              if h : (enum i).1.1 = t then
                h ▸ ψ (h ▸ e.symm y (enum i).1.1 (enum i).1.2)
              else 0 := by
            have h1 : e.symm (φ y) = e.symm (φ (e (e.symm y))) := by rw [e.apply_symm_apply]
            exact congrFun (congrFun (h1.trans (hφ (e.symm y))) (enum i).1.1) (enum i).1.2
          rw [hmk_coord, hφ_coord]
          by_cases hij : i = j
          · subst hij
            rw [dif_pos rfl, if_pos rfl, dif_pos rfl]
            change r - ψ r_y = 0
            simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, hπ, one_smul, sub_self]
          · have hgt : j.1 + 1 ≤ i.1 :=
              Nat.succ_le_of_lt (lt_of_le_of_ne hi (Ne.symm (Fin.val_ne_of_ne hij)))
            have hy0 : e.symm y (enum i).1.1 (enum i).1.2 = 0 := hySucc i hgt
            have hpne : (enum i).1 ≠ (enum j).1 :=
              fun h => hij (enum.injective (Subtype.ext h))
            by_cases hs : (enum i).1.1 = t
            · rw [dif_pos hs, if_neg (hpair_val_ne hpne hs), dif_pos hs, hy0]
              have hzero : ∀ {s₁ s₂ : Fin N} (h : s₁ = s₂)
                  (χ : RootSpace P M s₂.1 →ₗ[k] RootSpace P M s₂.1),
                  (h ▸ χ (h ▸ (0 : RootSpace P M s₁.1)) : RootSpace P M s₁.1) = 0 := by
                rintro s₁ _ rfl χ
                exact map_zero χ
              rw [hzero hs ψ, sub_self]
            · rw [dif_neg hs, dif_neg hs, sub_self]
        have hadd := U.add_mem (h₁.le hdiff) hφy
        simpa using hadd
      have hsucc_le : W j.succ ≤ U := by
        intro z hz
        let r : RootSpace P M t.1 := e.symm z t u
        have hdiff : z - mkSingle r ∈ W j.castSucc := by
          intro i hi
          rw [map_sub]
          change e.symm z (enum i).1.1 (enum i).1.2 -
            e.symm (mkSingle r) (enum i).1.1 (enum i).1.2 = 0
          rw [hmk_coord]
          by_cases hij : i = j
          · subst hij
            rw [dif_pos rfl, if_pos rfl]
            exact sub_self r
          · have hgt : j.1 + 1 ≤ i.1 :=
              Nat.succ_le_of_lt (lt_of_le_of_ne hi (Ne.symm (Fin.val_ne_of_ne hij)))
            have hz0 : e.symm z (enum i).1.1 (enum i).1.2 = 0 := hz i hgt
            have hmk0 : mkSingle r ∈ W j.succ := hmk_mem r
            have hr0' : e.symm (mkSingle r) (enum i).1.1 (enum i).1.2 = 0 := hmk0 i hgt
            rw [← hmk_coord, hz0, hr0', sub_zero]
        have hadd := U.add_mem (h₁.le hdiff) (hmk_in_U r)
        simpa using hadd
      exact not_lt_of_ge hsucc_le h₂
    let cs : CompositionSeries (Submodule E M) :=
      { length := d
        toFun := W
        step := hcov }
    have hhead : cs.head = ⊥ := by
      ext x
      simp only [Submodule.mem_bot]
      refine ⟨fun hx => ?_, fun hx => by subst hx; exact (W 0).zero_mem⟩
      apply e.symm.injective
      rw [map_zero]
      funext s v
      by_cases hnt : Nontrivial (RootSpace P M s.1)
      · let p : Pair := ⟨⟨s, v⟩, hnt⟩
        have hi := hx (enum.symm p) (Nat.zero_le _)
        have hep : enum (enum.symm p) = p := enum.apply_symm_apply p
        have h1 : (enum (enum.symm p)).1 = ⟨s, v⟩ := congrArg Subtype.val hep
        rcases h_e : (enum (enum.symm p)).1 with ⟨s', v'⟩
        rw [h_e] at h1 hi
        cases h1
        exact hi
      · have : Subsingleton (RootSpace P M s.1) := not_nontrivial_iff_subsingleton.mp hnt
        exact Subsingleton.elim _ _
    have hlast : cs.last = ⊤ := by
      ext x
      simp only [Submodule.mem_top, iff_true]
      intro i hi
      exact absurd hi (not_le_of_gt i.2)
    have hwf : ∀ (r : Submodule E M → Submodule E M → Prop),
        (∀ f : ℕ → Submodule E M, (∀ n, r (f (n + 1)) (f n)) → False) →
        WellFounded r := fun r hno =>
      ⟨fun a => by
        by_contra hna
        have hstep : ∀ U : { V : Submodule E M // ¬ Acc r V },
            ∃ V : { V : Submodule E M // ¬ Acc r V }, r V.1 U.1 := fun ⟨U, hU⟩ => by
          by_contra hall
          exact hU ⟨U, fun V hVU => not_not.mp fun hV => hall ⟨⟨V, hV⟩, hVU⟩⟩
        choose nxt hnxt using hstep
        let seq : ℕ → { V : Submodule E M // ¬ Acc r V } :=
          fun n => Nat.rec ⟨a, hna⟩ (fun _ => nxt) n
        exact hno (fun n => (seq n).1) (fun n => hnxt (seq n))⟩
    rw [isFiniteLength_iff_isNoetherian_isArtinian, isNoetherian_iff, isArtinian_iff]
    refine ⟨hwf (· > ·) fun f hf => ?_, hwf (· < ·) fun f hf => ?_⟩
    · have hsm : StrictMono (fun i : Fin (cs.length + 2) => f i.1) :=
        fun _ _ h => strictMono_nat_of_lt_succ hf h
      exact absurd (strict_chain_length_le_compositionSeries cs hhead hlast _ hsm) (by omega)
    · have hanti : StrictAnti f := strictAnti_nat_of_succ_lt hf
      have hsm : StrictMono (fun i : Fin (cs.length + 2) => f (cs.length + 1 - i.1)) :=
        fun a b hab => hanti (by
          have ha : a.1 < cs.length + 2 := a.2
          have hb : b.1 < cs.length + 2 := b.2
          have hab' : a.1 < b.1 := hab
          omega)
      exact absurd (strict_chain_length_le_compositionSeries cs hhead hlast _ hsm) (by omega)

/-- Sharp logarithmic depth bound for every endofinite left `ShiftLeavitt P`-module: if `M` has an
`End_{ShiftLeavitt P}(M)`-composition series of length `L` and a nonzero root vector at height
`-t` (that is, a direct summand isomorphic to `S_{t + 1}`), then `2^(t + 1) - 1 ≤ L`. -/
theorem two_pow_sub_one_le_endCompositionSeries_length {M : Type v} [AddCommGroup M]
    [Module (ShiftLeavitt P) M]
    (cs : CompositionSeries (Submodule (Module.End (ShiftLeavitt P) M) M))
    (hhead : cs.head = ⊥) (hlast : cs.last = ⊤) {t : ℕ}
    (hnt : Nontrivial (RootSpace P M t)) :
    2 ^ (t + 1) - 1 ≤ cs.length := by
  let N := max cs.length 1
  have hkill : ∀ x : M, ShiftLeavitt.specPoly P N • x = 0 :=
    specPoly_annihilate_of_pow_annihilate P
      (specPoly_pow_annihilate_of_compositionSeries P cs hhead hlast)
  obtain ⟨r₀, hr₀⟩ := exists_ne (0 : RootSpace P M t)
  have hr₀_val : r₀.1 ≠ 0 := fun h => hr₀ (Subtype.ext h)
  -- First, `t < N` because `specPoly P N` annihilates `r₀` while `z • r₀ = σ(-t) • r₀`.
  have ht : t < N := by
    have hev : ∀ n : ℕ, ShiftLeavitt.specPoly P n • r₀.1 =
        algebraMap k (ShiftLeavitt P)
          (∏ j ∈ Finset.range n, (P.σ (-(t : ℤ)) - P.σ (-(j : ℤ)))) • r₀.1 := by
      intro n
      induction n with
      | zero => simp [ShiftLeavitt.specPoly, ShiftLeavitt.specPolynomial]
      | succ n ih =>
        have hsp_succ : ShiftLeavitt.specPoly P (n + 1) =
            (ShiftLeavitt.z P - algebraMap k (ShiftLeavitt P) (P.σ (-(n : ℤ)))) *
              ShiftLeavitt.specPoly P n := by
          simp only [ShiftLeavitt.specPoly, ShiftLeavitt.specPolynomial, Finset.prod_range_succ,
            mul_comm, _root_.map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
        rw [hsp_succ, mul_smul, ih, sub_smul, ← mul_smul, ← Algebra.commutes, mul_smul, r₀.2.1,
          ← mul_smul, ← map_mul, ← mul_smul, ← map_mul, ← sub_smul, ← map_sub,
          mul_comm (P.σ (-(n : ℤ))), ← mul_sub, Finset.prod_range_succ]
    have h0 := (hev N).symm.trans (hkill r₀.1)
    by_contra hge
    have hprod_ne : (∏ j ∈ Finset.range N, (P.σ (-(t : ℤ)) - P.σ (-(j : ℤ)))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj =>
        P.σ_sub_ne_zero (by have := Finset.mem_range.mp hj; omega)
    have h1 := congrArg
      (algebraMap k (ShiftLeavitt P)
        (∏ j ∈ Finset.range N, (P.σ (-(t : ℤ)) - P.σ (-(j : ℤ))))⁻¹ • ·) h0
    rw [← mul_smul, ← map_mul, inv_mul_cancel₀ hprod_ne, map_one, one_smul, smul_zero] at h1
    exact hr₀_val h1
  -- Build a strict chain of `End_A(M)`-submodules of length `2^(t + 1) - 1`.
  let E := Module.End (ShiftLeavitt P) M
  let e := specPoly_module_linearEquiv P (M := M) (N := N) hkill
  set d := 2 ^ (t + 1) - 1
  let enum : Fin d ≃ TreeNode (t + 1) := (Fintype.equivFinOfCardEq (card_treeNode (t + 1))).symm
  let tF : Fin N := ⟨t, ht⟩
  let W : Fin (d + 1) → Submodule E M := fun j =>
    { carrier := { x : M | ∀ i : Fin d, j.1 ≤ i.1 → e.symm x tF (enum i) = 0 }
      zero_mem' := fun i _ => by
        change (e.symm 0) tF (enum i) = 0
        rw [map_zero]; rfl
      add_mem' := fun {x y} hx hy i hi => by
        change (e.symm (x + y)) tF (enum i) = 0
        rw [map_add]
        change e.symm x tF (enum i) + e.symm y tF (enum i) = 0
        rw [hx i hi, hy i hi, add_zero]
      smul_mem' := fun φ {x} hx i hi => by
        have hφ_root : ∀ (s : Fin N) (r : RootSpace P M s.1),
            ShiftLeavitt.z P • φ r.1 =
              algebraMap k (ShiftLeavitt P) (P.σ (-(s.1 : ℤ))) • φ r.1 ∧
            ShiftLeavitt.rootIdem P • φ r.1 = φ r.1 := fun s r =>
          ⟨by rw [← map_smul, r.2.1, map_smul], by rw [← map_smul, r.2.2]⟩
        let φF : (∀ s : Fin N, TreeIsotypic P (s.1 + 1) (RootSpace P M s.1)) →
            (∀ s : Fin N, TreeIsotypic P (s.1 + 1) (RootSpace P M s.1)) :=
          fun g s v => ⟨φ (g s v).1, hφ_root s (g s v)⟩
        have heφ : e (φF (e.symm x)) = φ x := by
          conv_rhs => rw [← e.apply_symm_apply x]
          change (∑ s : Fin N, ∑ v : TreeNode (s.1 + 1),
            ShiftLeavitt.qWord P v.1 • φ (e.symm x s v).1) =
            φ (∑ s : Fin N, ∑ v : TreeNode (s.1 + 1),
              ShiftLeavitt.qWord P v.1 • (e.symm x s v).1)
          simp [map_sum, map_smul]
        have hsymm : e.symm (φ x) = φF (e.symm x) :=
          e.injective (by rw [e.apply_symm_apply, heφ])
        change (e.symm (φ x)) tF (enum i) = 0
        rw [hsymm]
        apply Subtype.ext
        change φ (e.symm x tF (enum i)).1 = 0
        have hx0 : ((e.symm x) tF (enum i)).1 = 0 := congrArg Subtype.val (hx i hi)
        rw [hx0, map_zero] }
  have hstrict : StrictMono W := by
    classical
    refine Fin.strictMono_iff_lt_succ.mpr fun j => ?_
    have hle : W j.castSucc ≤ W j.succ := fun x hx i hi => hx i (Nat.le_of_succ_le hi)
    refine lt_of_le_of_ne hle fun heq => ?_
    let x : M := e (fun s v =>
      if h : s = tF then
        (if v.1 = (enum j).1 then h ▸ (r₀ : RootSpace P M tF.1) else 0)
      else 0)
    have hx_mem : x ∈ W j.succ := by
      intro i hi
      have hij : i ≠ j := fun h => by subst h; exact Nat.lt_irrefl i.1 hi
      have hvne : (enum i).1 ≠ (enum j).1 := fun h => hij (enum.injective (Subtype.ext h))
      have hcoord := congrFun (congrFun (e.symm_apply_apply (fun (s : Fin N)
        (v : TreeNode (s.1 + 1)) =>
          if h : s = tF then
            (if v.1 = (enum j).1 then h ▸ (r₀ : RootSpace P M tF.1) else 0)
          else 0)) tF) (enum i)
      change (e.symm x) tF (enum i) = 0
      exact hcoord.trans (by rw [dif_pos rfl, if_neg hvne])
    have hx_not : x ∉ W j.castSucc := fun hmem => by
      have h0 : (e.symm x) tF (enum j) = 0 := hmem j le_rfl
      have hcoord := congrFun (congrFun (e.symm_apply_apply (fun (s : Fin N)
        (v : TreeNode (s.1 + 1)) =>
          if h : s = tF then
            (if v.1 = (enum j).1 then h ▸ (r₀ : RootSpace P M tF.1) else 0)
          else 0)) tF) (enum j)
      rw [dif_pos rfl, if_pos rfl] at hcoord
      exact hr₀ (hcoord.symm.trans h0)
    exact hx_not (heq ▸ hx_mem)
  exact strict_chain_length_le_compositionSeries cs hhead hlast W hstrict

end ShiftLeavittRingProps

/-! #### Positive generic-module theorem for infinite-dimensional left Ore and Noetherian domains -/

section OreDomainConverse

variable (k A : Type u) [Field k] [Ring A] [Algebra k A]

/-- For any left Ore domain `A`, every left `A`-linear endomorphism of the left Ore division ring
of fractions `D = A[A⁰⁻¹]` is given by right multiplication `x ↦ x * f(1)`. -/
lemma oreDivisionRing_end_apply [Nontrivial A] [NoZeroDivisors A] [OreLocalization.OreSet A⁰]
    (f : Module.End A A[A⁰⁻¹]) (x : A[A⁰⁻¹]) :
    f x = x * f 1 := by
  induction x using OreLocalization.ind with
  | _ r s =>
    have hnum_smul : ∀ (a : A) (y : A[A⁰⁻¹]),
        a • y = OreLocalization.numeratorRingHom a * y := fun a y => by
      rw [OreLocalization.numeratorRingHom_apply]
      have h1 : (a /ₒ (1 : A⁰) : A[A⁰⁻¹]) = a • (1 /ₒ (1 : A⁰)) := by
        rw [OreLocalization.smul_oreDiv_one, smul_eq_mul, mul_one]
      rw [h1, smul_mul_assoc, ← OreLocalization.one_def, one_mul]
    have hs_smul : (s : A) • (r /ₒ s : A[A⁰⁻¹]) = (r /ₒ (1 : A⁰)) := by
      rw [hnum_smul, OreLocalization.numeratorRingHom_apply,
        OreLocalization.oreDiv_mul_char (s : A) r (1 : A⁰) s 1 (1 : A⁰) (by simp),
        one_mul, one_mul]
    have hf1 : (s : A) • f (r /ₒ s) = OreLocalization.numeratorRingHom r * f 1 := by
      rw [← map_smul, hs_smul,
        show (r /ₒ (1 : A⁰) : A[A⁰⁻¹]) = r • (1 : A[A⁰⁻¹]) by
          rw [hnum_smul, mul_one]; rfl,
        map_smul, hnum_smul]
    rw [hnum_smul] at hf1
    have hs_ne : (OreLocalization.numeratorRingHom (s : A) : A[A⁰⁻¹]) ≠ 0 := by
      intro h0
      have hinj : Function.Injective (OreLocalization.numeratorHom : A → A[A⁰⁻¹]) :=
        OreLocalization.numeratorHom_inj fun a ha => (mem_nonZeroDivisors_iff.mp ha).1
      exact nonZeroDivisors.ne_zero s.2
        (hinj (h0.trans (map_zero OreLocalization.numeratorRingHom).symm))
    have hs_x : OreLocalization.numeratorRingHom (s : A) * ((r /ₒ s) * f 1) =
        OreLocalization.numeratorRingHom r * f 1 := by
      rw [← mul_assoc, ← hnum_smul, hs_smul]
      rfl
    exact mul_left_cancel₀ hs_ne (hf1.trans hs_x.symm)

/-- The left Ore division ring of fractions `D = A[A⁰⁻¹]` is simple (endolength `1`) over its
endomorphism ring `End_A(D)`. -/
theorem isSimpleModule_end_oreDivisionRing [Nontrivial A] [NoZeroDivisors A]
    [OreLocalization.OreSet A⁰] :
    IsSimpleModule (Module.End A A[A⁰⁻¹]) A[A⁰⁻¹] := by
  refine (isSimpleModule_iff _ _).mpr ⟨fun U => ?_⟩
  by_cases hU : U = ⊥
  · left; exact hU
  · right
    obtain ⟨x, hxU, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
    rw [eq_top_iff]
    intro y _
    let R : Module.End A A[A⁰⁻¹] :=
      { toFun := fun z => z * (x⁻¹ * y)
        map_add' := fun z₁ z₂ => add_mul z₁ z₂ _
        map_smul' := fun a z => smul_mul_assoc a z (x⁻¹ * y) }
    have hmem : R • x ∈ U := U.smul_mem R hxU
    change x * (x⁻¹ * y) ∈ U at hmem
    rwa [← mul_assoc, mul_inv_cancel₀ hx0, one_mul] at hmem

/-- Positive Ore-domain converse: every infinite-dimensional left Ore domain `A` over a field `k`
(of arbitrary characteristic) admits a generic left `A`-module of endolength `1`, namely its left
Ore division ring of fractions `A[A⁰⁻¹]`. -/
theorem exists_genericModule_of_leftOreDomain [Nontrivial A] [NoZeroDivisors A]
    [OreLocalization.OreSet A⁰] (hinf : ¬ FiniteDimensional k A) :
    ∃ M : ModuleCat.{u} A, IsGenericModule k M ∧
      IsSimpleModule (Module.End A M) M := by
  let M : ModuleCat.{u} A := ModuleCat.of A A[A⁰⁻¹]
  have hind : IsIndecomposableModule M := by
    refine ⟨(inferInstance : Nontrivial A[A⁰⁻¹]), fun e he => ?_⟩
    let d : A[A⁰⁻¹] := e 1
    have hd : d * d = d := by
      have h1 : e (e 1) = e 1 := LinearMap.congr_fun he 1
      have h2 : e (e 1) = e 1 * e 1 := oreDivisionRing_end_apply A e (e 1)
      exact h2.symm.trans h1
    have hmul : d * (d - 1) = 0 := by rw [mul_sub, mul_one, sub_eq_zero]; exact hd
    rcases mul_eq_zero.mp hmul with h0 | h1
    · left
      ext x
      change e x = 0
      rw [oreDivisionRing_end_apply A e x, show e 1 = 0 from h0, mul_zero]
    · right
      ext x
      change e x = x
      rw [oreDivisionRing_end_apply A e x, show e 1 = 1 from sub_eq_zero.mp h1, mul_one]
  have hnotfd : ¬ IsFiniteDimensional k M := by
    intro hfd
    have : FiniteDimensional k A[A⁰⁻¹] :=
      (isFiniteDimensional_iff (k := k) (A := A) (M := A[A⁰⁻¹])).mp hfd
    let ι : A →ₗ[k] A[A⁰⁻¹] :=
      { toFun := OreLocalization.numeratorRingHom
        map_add' := map_add _
        map_smul' := fun c a => by
          rw [Algebra.smul_def, map_mul, Algebra.smul_def]
          rfl }
    have hι : Function.Injective ι :=
      OreLocalization.numeratorHom_inj fun a ha => (mem_nonZeroDivisors_iff.mp ha).1
    exact hinf (FiniteDimensional.of_injective ι hι)
  have hsimple : IsSimpleModule (Module.End A M) M :=
    isSimpleModule_end_oreDivisionRing A
  have hfl : IsFiniteLength (Module.End A M) M := by
    have : IsSimpleModule (Module.End A M) M := hsimple
    let cs : CompositionSeries (Submodule (Module.End A M) M) :=
      { length := 1
        toFun := ![⊥, ⊤]
        step := fun i => by
          have hi : i = 0 := Fin.eq_zero i
          subst hi
          exact ⟨bot_lt_top, fun U h₁ h₂ =>
            (eq_bot_or_eq_top U).elim (fun h => h₁.ne' h) (fun h => h₂.ne h)⟩ }
    exact isFiniteLength_of_exists_compositionSeries ⟨cs, rfl, rfl⟩
  exact ⟨M, ⟨hind, hnotfd, hfl⟩, hsimple⟩

/-- Goldie-Ore theorem for left Noetherian domains: every left Noetherian domain satisfies the left
Ore condition on `A⁰`. -/
theorem nonempty_leftOreSet_of_isNoetherian_domain [Nontrivial A] [NoZeroDivisors A]
    [IsNoetherianRing A] : Nonempty (OreLocalization.OreSet A⁰) := by
  rw [OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors]
  intro r s
  by_cases hr : r = 0
  · subst hr
    exact ⟨0, 1, by simp⟩
  · classical
    have hs : (s : A) ≠ 0 := nonZeroDivisors.ne_zero s.2
    let L : ℕ →o Ideal A :=
      { toFun := fun n => Ideal.span ((Finset.range n).image (fun j => r * (s : A) ^ j) : Set A)
        monotone' := fun a b hab =>
          Ideal.span_mono
            (Finset.coe_subset.mpr (Finset.image_subset_image (Finset.range_mono hab))) }
    obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr ‹IsNoetherianRing A› L
    have hmem : r * (s : A) ^ n ∈ L n := by
      rw [hn (n + 1) (Nat.le_succ n)]
      exact Ideal.subset_span
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_self n))))
    have hex_comb : ∀ x ∈ L n, ∃ c : ℕ → A,
        x = ∑ j ∈ Finset.range n, c j * (r * (s : A) ^ j) := by
      intro x hx
      refine Submodule.span_induction
        (p := fun y _ => ∃ c : ℕ → A, y = ∑ j ∈ Finset.range n, c j * (r * (s : A) ^ j))
        (fun y hy => ?_) ⟨fun _ => 0, by simp⟩
        (fun y₁ y₂ _ _ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ =>
          ⟨fun j => c₁ j + c₂ j, by simp [hc₁, hc₂, add_mul, Finset.sum_add_distrib]⟩)
        (fun a y _ ⟨c, hc⟩ =>
          ⟨fun j => a * c j, by simp [hc, mul_assoc, Finset.mul_sum]⟩) hx
      obtain ⟨j₀, hj₀, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      refine ⟨fun j => if j = j₀ then 1 else 0, ?_⟩
      simp [hj₀]
    obtain ⟨c, hc⟩ := hex_comb _ hmem
    have hpos_n : 0 < n := by
      by_contra hn0
      have : n = 0 := Nat.eq_zero_of_not_pos hn0
      subst this
      simp only [Finset.range_zero, Finset.sum_empty, pow_zero, mul_one] at hc
      exact hr hc
    have hex_nz : ∃ j : ℕ, j < n ∧ c j ≠ 0 := by
      by_contra hall
      have hsum0 : (∑ j ∈ Finset.range n, c j * (r * (s : A) ^ j)) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hcj : c j = 0 := not_not.mp fun h => hall ⟨j, Finset.mem_range.mp hj, h⟩
          rw [hcj, zero_mul]
      exact mul_ne_zero hr (pow_ne_zero n hs) (hc.trans hsum0)
    classical
    let m := Nat.find hex_nz
    obtain ⟨hm_lt, hcm_ne⟩ := Nat.find_spec hex_nz
    have hcm_zero : ∀ j < m, c j = 0 := fun j hj =>
      not_not.mp fun hne => Nat.find_min hex_nz hj ⟨lt_trans hj hm_lt, hne⟩
    -- Factor `(s : A) ^ m` on the right from `hc`.
    let r' : A := r * (s : A) ^ (n - m - 1) -
      ∑ i ∈ Finset.range (n - m - 1), c (m + 1 + i) * r * (s : A) ^ i
    have hsplit : (∑ j ∈ Finset.range n, c j * (r * (s : A) ^ j)) =
        c m * r * (s : A) ^ m +
          (∑ i ∈ Finset.range (n - m - 1), c (m + 1 + i) * r * (s : A) ^ i) *
            (s : A) ^ (m + 1) := by
      have hn_eq : n = (m + 1) + (n - m - 1) := by omega
      conv_lhs => rw [hn_eq, Finset.sum_range_add, Finset.sum_range_succ]
      have hinit : (∑ j ∈ Finset.range m, c j * (r * (s : A) ^ j)) = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [hcm_zero j (Finset.mem_range.mp hj), zero_mul]
      rw [hinit, zero_add, mul_assoc (c m) r ((s : A) ^ m), Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show m + 1 + i = i + (m + 1) by omega, pow_add]
      simp only [mul_assoc]
    have hpow_n : r * (s : A) ^ n = (r * (s : A) ^ (n - m - 1)) * (s : A) ^ (m + 1) := by
      rw [mul_assoc, ← pow_add, show n - m - 1 + (m + 1) = n by omega]
    have heq_pow : (c m * r) * (s : A) ^ m = (r' * (s : A)) * (s : A) ^ m := by
      have h1 : (r' * (s : A)) * (s : A) ^ m = r' * (s : A) ^ (m + 1) := by
        rw [mul_assoc, ← pow_succ']
      rw [h1]
      dsimp [r']
      rw [sub_mul, ← hpow_n, hc, hsplit]
      abel
    have heq : c m * r = r' * (s : A) := mul_right_cancel₀ (pow_ne_zero m hs) heq_pow
    exact ⟨r', ⟨c m, mem_nonZeroDivisors_of_ne_zero hcm_ne⟩, heq⟩

/-- Every infinite-dimensional left Noetherian domain `A` over a field `k` (including `U(𝔤)` for
any nonzero finite-dimensional Lie algebra `𝔤`, every Weyl algebra `A_n(k)`, and every iterated Ore
extension of `k`) admits a generic left `A`-module of endolength `1`. -/
theorem exists_genericModule_of_isNoetherian_domain [Nontrivial A] [NoZeroDivisors A]
    [IsNoetherianRing A] (hinf : ¬ FiniteDimensional k A) :
    ∃ M : ModuleCat.{u} A, IsGenericModule k M ∧
      IsSimpleModule (Module.End A M) M := by
  obtain ⟨hOre⟩ := nonempty_leftOreSet_of_isNoetherian_domain A
  exact exists_genericModule_of_leftOreDomain k A hinf

/-- Every infinite-dimensional commutative integral domain `R` over a field `k` admits a generic
`R`-module of endolength `1` (its fraction field). -/
theorem exists_genericModule_of_commDomain (R : Type u) [CommRing R] [IsDomain R] [Algebra k R]
    (hinf : ¬ FiniteDimensional k R) :
    ∃ M : ModuleCat.{u} R, IsGenericModule k M ∧
      IsSimpleModule (Module.End R M) M := by
  have : OreLocalization.OreSet R⁰ :=
    OreLocalization.oreSetOfNoZeroDivisors (fun r _ => r) (fun _ s => s)
      (fun r s => mul_comm (s : R) r)
  exact exists_genericModule_of_leftOreDomain k R hinf

end OreDomainConverse

end StructuralAndOre

/-! ### Section 6: Counterexamples Across All Non-Locally-Finite Fields and Main Disproof -/

section MainTheorems

/-- Field-theoretic characterization of `IsLocallyFiniteField k`: every unit of `k` has finite
multiplicative order if and only if `k` has prime characteristic `p` and is algebraic over `𝔽_p`. -/
theorem isLocallyFiniteField_iff (k : Type u) [Field k] :
    IsLocallyFiniteField k ↔
      ∃ (p : ℕ) (_ : Fact p.Prime) (_ : Algebra (ZMod p) k),
        Algebra.IsAlgebraic (ZMod p) k := by
  refine ⟨fun h => ?_, ?_⟩
  · set p := ringChar k
    have hp0 : p ≠ 0 := by
      intro h0
      have : CharP k 0 := h0 ▸ (inferInstance : CharP k p)
      have : CharZero k := CharP.charP_to_charZero k
      obtain ⟨n, hn, hpow⟩ :=
        isOfFinOrder_iff_pow_eq_one.mp (h (Units.mk0 (2 : k) (by norm_num)))
      have hval : ((2 : k) ^ n) = 1 := by
        simpa using congrArg Units.val hpow
      have hnat : (2 ^ n : ℕ) = 1 := Nat.cast_injective (R := k) (by simpa using hval)
      have : 1 < 2 ^ n := Nat.one_lt_two_pow (Nat.ne_of_gt hn)
      omega
    have : CharP k p := inferInstance
    have hprime : p.Prime := (CharP.char_is_prime_or_zero k p).resolve_right hp0
    have : Fact p.Prime := ⟨hprime⟩
    let : Algebra (ZMod p) k := (ZMod.castHom (dvd_refl p) k).toAlgebra
    refine ⟨p, inferInstance, inferInstance, ⟨fun x => ?_⟩⟩
    by_cases hx : x = 0
    · subst hx; exact isAlgebraic_zero
    · obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (h (Units.mk0 x hx))
      have hxn : x ^ n = 1 := by simpa using congrArg Units.val hpow
      refine ⟨Polynomial.X ^ n - 1, Polynomial.X_pow_sub_C_ne_zero hn 1, ?_⟩
      simp [hxn]
  · rintro ⟨p, hp, halg_inst, halg⟩ ζ
    let : Fact p.Prime := hp
    let : Algebra (ZMod p) k := halg_inst
    have : Algebra.IsAlgebraic (ZMod p) k := halg
    obtain ⟨q, hq0, hqeval⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ZMod p) (ζ : k)
    let d := q.natDegree
    -- Every power `(ζ : k) ^ n` lies in the finite `𝔽_p`-subspace spanned by `1, ζ, ..., ζ^(d-1)`.
    classical
    let V : Submodule (ZMod p) k :=
      Submodule.span (ZMod p) ((Finset.range d).image (fun i : ℕ => (ζ : k) ^ i) : Set k)
    have hmem_pow : ∀ n : ℕ, (ζ : k) ^ n ∈ V := by
      intro n
      have hrem : Polynomial.aeval (ζ : k)
          (Polynomial.X ^ n %ₘ (Polynomial.C q.leadingCoeff⁻¹ * q)) =
          (ζ : k) ^ n := by
        set qm : (ZMod p)[X] := Polynomial.C q.leadingCoeff⁻¹ * q
        have hmon : qm.Monic := by
          rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
            inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hq0)]
        have hqm_eval : Polynomial.aeval (ζ : k) qm = 0 := by
          simp [qm, hqeval]
        have hdiv := Polynomial.modByMonic_add_div (Polynomial.X ^ n) qm
        have hev := congrArg (Polynomial.aeval (ζ : k)) hdiv
        simpa [hqm_eval] using hev
      set qm : (ZMod p)[X] := Polynomial.C q.leadingCoeff⁻¹ * q
      have hmon : qm.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hq0)]
      have hdeg_qm : qm.natDegree = d := by
        rw [Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq0))]
      set rem := Polynomial.X ^ n %ₘ qm
      have hrem_eq : Polynomial.aeval (ζ : k) rem = (ζ : k) ^ n := hrem
      have hrem_lt : rem.natDegree < d := by
        by_cases hr0 : rem = 0
        · rw [hr0, Polynomial.natDegree_zero]
          by_contra hd0
          have hdeg0 : q.natDegree = 0 := Nat.eq_zero_of_not_pos hd0
          have hqc := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
          rw [hqc, Polynomial.aeval_C] at hqeval
          apply hq0
          rw [hqc, Polynomial.C_eq_zero]
          exact (injective_iff_map_eq_zero _).mp (RingHom.injective _) _ hqeval
        · have hlt := Polynomial.degree_modByMonic_lt (Polynomial.X ^ n) hmon
          rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hmon.ne_zero,
            hdeg_qm] at hlt
          exact Nat.cast_lt.mp hlt
      rw [← hrem_eq, Polynomial.aeval_eq_sum_range' hrem_lt]
      refine Submodule.sum_mem V fun i hi => ?_
      refine V.smul_mem (rem.coeff i) ?_
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hi))
    -- `V` is finite because `ZMod p` is finite and `V` is spanned by `d` vectors.
    let surjMap : (Fin d → ZMod p) → V := fun c =>
      ⟨∑ i : Fin d, c i • (ζ : k) ^ i.1,
        Submodule.sum_mem V fun i _ => V.smul_mem (c i)
          (Submodule.subset_span (Finset.mem_coe.mpr
            (Finset.mem_image_of_mem _ (Finset.mem_range.mpr i.2))))⟩
    have hV_sub : ∀ v : V, ∃ c : Fin d → ZMod p, surjMap c = v := by
      rintro ⟨x, hx⟩
      refine Submodule.span_induction
        (p := fun y hy => ∃ c : Fin d → ZMod p, surjMap c = ⟨y, hy⟩)
        (fun y hy => ?_) ⟨0, Subtype.ext (by simp [surjMap])⟩
        (fun y₁ y₂ hy₁ hy₂ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ =>
          ⟨c₁ + c₂, Subtype.ext (by
            have h1 : (∑ i : Fin d, c₁ i • (ζ : k) ^ i.1) = y₁ := congrArg Subtype.val hc₁
            have h2 : (∑ i : Fin d, c₂ i • (ζ : k) ^ i.1) = y₂ := congrArg Subtype.val hc₂
            change (∑ i : Fin d, (c₁ i + c₂ i) • (ζ : k) ^ i.1) = y₁ + y₂
            simp only [add_smul, Finset.sum_add_distrib, h1, h2])⟩)
        (fun a y hy ⟨c, hc⟩ =>
          ⟨a • c, Subtype.ext (by
            have h1 : (∑ i : Fin d, c i • (ζ : k) ^ i.1) = y := congrArg Subtype.val hc
            change (∑ i : Fin d, (a * c i) • (ζ : k) ^ i.1) = a • y
            simp only [mul_smul, ← Finset.smul_sum, h1])⟩) hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      refine ⟨Pi.single ⟨i, Finset.mem_range.mp hi⟩ 1, Subtype.ext ?_⟩
      simp [surjMap, Pi.single_apply]
    have : Finite V := Finite.of_surjective surjMap hV_sub
    have hnotinj : ¬ Function.Injective (fun n : ℕ => (⟨(ζ : k) ^ n, hmem_pow n⟩ : V)) :=
      not_injective_infinite_finite _
    simp only [Function.Injective, Subtype.ext_iff, not_forall] at hnotinj
    obtain ⟨a, b, hab_eq, hab_ne⟩ := hnotinj
    have hu_eq : ζ ^ a = ζ ^ b := Units.ext (by simpa using hab_eq)
    rcases lt_or_gt_of_ne hab_ne with hlt | hgt
    · refine isOfFinOrder_iff_pow_eq_one.mpr ⟨b - a, Nat.sub_pos_of_lt hlt, ?_⟩
      have : ζ ^ a * ζ ^ (b - a) = ζ ^ a * 1 := by
        rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one, hu_eq]
      exact mul_left_cancel this
    · refine isOfFinOrder_iff_pow_eq_one.mpr ⟨a - b, Nat.sub_pos_of_lt hgt, ?_⟩
      have : ζ ^ b * ζ ^ (a - b) = ζ ^ b * 1 := by
        rw [← pow_add, Nat.add_sub_of_le hgt.le, mul_one, hu_eq.symm]
      exact mul_left_cancel this

/-- No field of characteristic zero is locally finite. -/
theorem not_isLocallyFiniteField_of_charZero (k : Type u) [Field k] [CharZero k] :
    ¬ IsLocallyFiniteField k := by
  intro h
  obtain ⟨n, hn, hpow⟩ :=
    isOfFinOrder_iff_pow_eq_one.mp (h (Units.mk0 (2 : k) (by norm_num)))
  have hnat : (2 ^ n : ℕ) = 1 :=
    Nat.cast_injective (R := k) (by simpa using congrArg Units.val hpow)
  have : 1 < 2 ^ n := Nat.one_lt_two_pow (Nat.ne_of_gt hn)
  omega

/-- Every non-locally-finite field is infinite. -/
theorem infinite_of_not_isLocallyFiniteField {k : Type u} [Field k]
    (hk : ¬ IsLocallyFiniteField k) : Infinite k := by
  have hex : ∃ ζ : kˣ, ¬ IsOfFinOrder ζ := by
    by_contra hall
    exact hk fun ζ => not_not.mp fun hζ => hall ⟨ζ, hζ⟩
  obtain ⟨ζ, hζ⟩ := hex
  exact Infinite.of_injective (ShiftParams.multiplicative ζ hζ).σ
    (ShiftParams.multiplicative ζ hζ).σ_injective

/-- Master counterexample package for `ShiftLeavitt P`: for any field `k` and injective affine-shift
datum `P : ShiftParams k`, `ShiftLeavitt P` is finitely presented (`5` generators, `12` relations),
has infinite representation type, yet admits no generic left module (and every endofinite left
module is semisimple). -/
theorem counterexample_shiftLeavitt {k : Type u} [Field k] (P : ShiftParams k) :
    IsFinitelyPresented k (ShiftLeavitt P) ∧
      HasInfiniteRepresentationType k (ShiftLeavitt P) ∧
      ¬ ∃ M : ModuleCat.{u} (ShiftLeavitt P), IsGenericModule k M :=
  ⟨ShiftLeavitt.isFinitelyPresented P, hasInfiniteRepresentationType P,
    not_exists_genericModule_shiftLeavitt P⟩

/-- Characteristic-zero universal counterexample: over EVERY field `k` of characteristic zero
(including `ℚ`, `ℝ`, `ℂ`, and every algebraically closed field of characteristic zero), the
integer-coefficient `5`-generator, `12`-relation algebra `TruncatedLeavitt k` is finitely presented
and of infinite representation type, yet admits no generic left module. -/
theorem counterexample_truncatedLeavitt (k : Type u) [Field k] [CharZero k] :
    IsFinitelyPresented k (TruncatedLeavitt k) ∧
      HasInfiniteRepresentationType k (TruncatedLeavitt k) ∧
      ¬ ∃ M : ModuleCat.{u} (TruncatedLeavitt k), IsGenericModule k M :=
  counterexample_shiftLeavitt (ShiftParams.additive k)

/-- Arbitrary-characteristic multiplicative counterexample: over any field `k` (of characteristic
`0` or `p > 0`) and any unit `ζ : kˣ` of infinite multiplicative order, the `5`-generator,
`12`-relation algebra `MultTruncatedLeavitt ζ hζ` is finitely presented and of infinite
representation type, yet admits no generic left module. -/
theorem counterexample_multTruncatedLeavitt {k : Type u} [Field k] (ζ : kˣ)
    (hζ : ¬ IsOfFinOrder ζ) :
    IsFinitelyPresented k (MultTruncatedLeavitt ζ hζ) ∧
      HasInfiniteRepresentationType k (MultTruncatedLeavitt ζ hζ) ∧
      ¬ ∃ M : ModuleCat.{u} (MultTruncatedLeavitt ζ hζ), IsGenericModule k M :=
  counterexample_shiftLeavitt (ShiftParams.multiplicative ζ hζ)

/-- General non-locally-finite field theorem: over EVERY field `k` (of arbitrary characteristic)
that is not locally finite (that is, either `char(k) = 0` or `char(k) = p > 0` with `k` not
algebraic over `𝔽_p`), there exists a `5`-generator, `12`-relation finitely presented associative
unital `k`-algebra of infinite representation type admitting no generic left module. -/
theorem exists_counterexample_of_not_locallyFinite (k : Type u) [Field k]
    (hk : ¬ IsLocallyFiniteField k) :
    ∃ (A : Type u) (_ : Ring A) (_ : Algebra k A),
      IsFinitelyPresented k A ∧
      HasInfiniteRepresentationType k A ∧
      ¬ ∃ M : ModuleCat.{u} A, IsGenericModule k M := by
  have hex : ∃ ζ : kˣ, ¬ IsOfFinOrder ζ := by
    by_contra hall
    exact hk fun ζ => not_not.mp fun hζ => hall ⟨ζ, hζ⟩
  obtain ⟨ζ, hζ⟩ := hex
  exact ⟨MultTruncatedLeavitt ζ hζ, inferInstance, inferInstance,
    counterexample_multTruncatedLeavitt ζ hζ⟩

private lemma ratFunc_X_unit_not_isOfFinOrder (F : Type*) [Field F] :
    ¬ IsOfFinOrder (Units.mk0 (RatFunc.X : RatFunc F) RatFunc.X_ne_zero) := by
  intro hfin
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have hval : (RatFunc.X : RatFunc F) ^ n = 1 := by
    simpa using congrArg Units.val hpow
  have hpoly : (Polynomial.X : F[X]) ^ n = 1 := by
    apply (IsFractionRing.injective F[X] (RatFunc F))
    simpa [map_pow, RatFunc.algebraMap_X] using hval
  have hdeg := congrArg Polynomial.natDegree hpoly
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at hdeg
  exact Nat.ne_of_gt hn hdeg

/-- Positive-characteristic counterexample over `𝔽_p(X)` for every prime `p`: `k = RatFunc (ZMod p)`
is an infinite field of prime characteristic `p` admitting an explicit `5`-generator, `12`-relation
finitely presented `k`-algebra of infinite representation type with no generic left module. -/
theorem counterexample_ratFunc_zmod (p : ℕ) [Fact p.Prime] :
    CharP (RatFunc (ZMod p)) p ∧
      Infinite (RatFunc (ZMod p)) ∧
      ∃ (A : Type) (_ : Ring A) (_ : Algebra (RatFunc (ZMod p)) A),
        IsFinitelyPresented (RatFunc (ZMod p)) A ∧
        HasInfiniteRepresentationType (RatFunc (ZMod p)) A ∧
        ¬ ∃ M : ModuleCat.{0} A, IsGenericModule (RatFunc (ZMod p)) M := by
  have hchar : CharP (RatFunc (ZMod p)) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (RatFunc (ZMod p))).injective p
  have hnot_lf : ¬ IsLocallyFiniteField (RatFunc (ZMod p)) := fun h =>
    ratFunc_X_unit_not_isOfFinOrder (ZMod p) (h _)
  exact ⟨hchar, infinite_of_not_isLocallyFiniteField hnot_lf,
    exists_counterexample_of_not_locallyFinite (RatFunc (ZMod p)) hnot_lf⟩

/-- Algebraically closed positive-characteristic counterexample for every prime `p`:
`K = AlgebraicClosure (𝔽_p(X))` is an infinite algebraically closed field of prime characteristic
`p` admitting an explicit `5`-generator, `12`-relation finitely presented `K`-algebra of infinite
representation type with no generic left module. -/
theorem counterexample_algClosure_ratFunc_zmod (p : ℕ) [Fact p.Prime] :
    IsAlgClosed (AlgebraicClosure (RatFunc (ZMod p))) ∧
      CharP (AlgebraicClosure (RatFunc (ZMod p))) p ∧
      Infinite (AlgebraicClosure (RatFunc (ZMod p))) ∧
      ∃ (A : Type) (_ : Ring A) (_ : Algebra (AlgebraicClosure (RatFunc (ZMod p))) A),
        IsFinitelyPresented (AlgebraicClosure (RatFunc (ZMod p))) A ∧
        HasInfiniteRepresentationType (AlgebraicClosure (RatFunc (ZMod p))) A ∧
        ¬ ∃ M : ModuleCat.{0} A,
            IsGenericModule (AlgebraicClosure (RatFunc (ZMod p))) M := by
  let k := RatFunc (ZMod p)
  let K := AlgebraicClosure k
  have hchar : CharP K p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  let ζ : Kˣ := Units.map (algebraMap k K).toMonoidHom
    (Units.mk0 (RatFunc.X : k) RatFunc.X_ne_zero)
  have hζ : ¬ IsOfFinOrder ζ := by
    intro hfin
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    have hval : algebraMap k K ((RatFunc.X : k) ^ n) = algebraMap k K 1 := by
      have := congrArg Units.val hpow
      simpa [ζ, map_pow] using this
    have hx : (Units.mk0 (RatFunc.X : k) RatFunc.X_ne_zero) ^ n = 1 :=
      Units.ext (by simpa using (algebraMap k K).injective hval)
    exact ratFunc_X_unit_not_isOfFinOrder (ZMod p) (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hx⟩)
  have hnot_lf : ¬ IsLocallyFiniteField K := fun h => hζ (h ζ)
  exact ⟨inferInstance, hchar, infinite_of_not_isLocallyFiniteField hnot_lf,
    MultTruncatedLeavitt ζ hζ, inferInstance, inferInstance,
    counterexample_multTruncatedLeavitt ζ hζ⟩

/-- Negative resolution of MathOverflow 500099 in every universe `u`: it is false that every
finitely presented associative unital algebra over an infinite field with infinitely many pairwise
non-isomorphic finite-dimensional indecomposable left modules admits a generic left module. -/
theorem not_main :
    ¬ (∀ (k A : Type u) [Field k] [Infinite k] [Ring A] [Algebra k A],
      IsFinitelyPresented k A →
      (∃ M : ℕ → ModuleCat.{u} A,
        (∀ i, IsFiniteDimensional k (M i) ∧ IsIndecomposableModule (M i)) ∧
        ∀ i j, i ≠ j → IsEmpty (M i ≃ₗ[A] M j)) →
      ∃ M : ModuleCat.{u} A, IsIndecomposableModule M ∧
        ¬ IsFiniteDimensional k M ∧ IsFiniteLength (Module.End A M) M) := by
  intro h
  let k : Type u := ULift.{u} ℚ
  have : CharZero k := ⟨fun a b hab => Nat.cast_injective (ULift.up.inj hab)⟩
  have : Infinite k := Infinite.of_injective (fun n : ℕ => (n : k)) Nat.cast_injective
  obtain ⟨hfp, hinf, hno⟩ := counterexample_truncatedLeavitt k
  exact hno (h k (TruncatedLeavitt k) hfp hinf)

end MainTheorems

end Mathoverflow500099

end
