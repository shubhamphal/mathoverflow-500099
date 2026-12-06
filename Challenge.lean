module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

@[expose] public section
set_option maxSynthPendingDepth 3
namespace Mathoverflow500099
open Polynomial
open scoped nonZeroDivisors
universe u v
section ProblemPredicates
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
def IsFinitelyPresented (k A : Type u) [Field k] [Ring A] [Algebra k A] : Prop :=
  ∃ (n : ℕ) (f : FreeAlgebra k (Fin n) →ₐ[k] A)
    (relations : Finset (FreeAlgebra k (Fin n))),
      Function.Surjective f ∧ TwoSidedIdeal.ker f = TwoSidedIdeal.span (↑relations)
def IsIndecomposableModule (M : ModuleCat.{u} A) : Prop :=
  Nontrivial M ∧ ∀ e : Module.End A M, e * e = e → e = 0 ∨ e = 1
def IsFiniteDimensional (k : Type u) [Field k] [Algebra k A] (M : ModuleCat.{u} A) : Prop :=
  letI : Module k M := Module.compHom M (algebraMap k A)
  FiniteDimensional k M
def IsGenericModule (k : Type u) [Field k] [Algebra k A] (M : ModuleCat.{u} A) : Prop :=
  IsIndecomposableModule M ∧ ¬ IsFiniteDimensional k M ∧ IsFiniteLength (Module.End A M) M
def HasInfiniteRepresentationType (k A : Type u) [Field k] [Ring A] [Algebra k A] : Prop :=
  ∃ M : ℕ → ModuleCat.{u} A,
    (∀ i, IsFiniteDimensional k (M i) ∧ IsIndecomposableModule (M i)) ∧
    ∀ i j, i ≠ j → IsEmpty (M i ≃ₗ[A] M j)
def IsStronglyUnbounded (k A : Type u) [Field k] [Ring A] [Algebra k A] : Prop :=
  Set.Infinite { d : ℕ | ∃ M : ℕ → ModuleCat.{u} A,
    (∀ i, IsFiniteDimensional k (M i) ∧ IsIndecomposableModule (M i) ∧
      @Module.finrank k (M i) _ _ (Module.compHom (M i) (algebraMap k A)) = d) ∧
    ∀ i j, i ≠ j → IsEmpty (M i ≃ₗ[A] M j) }
def IsLocallyFiniteField (k : Type u) [Field k] : Prop :=
  ∀ ζ : kˣ, IsOfFinOrder ζ
end ProblemPredicates
structure ShiftParams (k : Type u) [Field k] where
  α : kˣ
  β : k
  σ : ℤ → k
  σ_injective : Function.Injective σ
  σ_step : ∀ n : ℤ, (α : k) * σ n + β = σ (n + 1)
namespace ShiftParams
lemma additive_step (k : Type u) [Field k] (n : ℤ) :
    ((1 : kˣ) : k) * (n : k) + 1 = ((n + 1 : ℤ) : k) := by sorry
def additive (k : Type u) [Field k] [CharZero k] : ShiftParams k where
  α := 1
  β := 1
  σ := fun n => (n : k)
  σ_injective := Int.cast_injective
  σ_step := additive_step k
lemma zpow_injective_of_not_isOfFinOrder {k : Type u} [Field k] {ζ : kˣ}
    (hζ : ¬ IsOfFinOrder ζ) : Function.Injective (fun n : ℤ => ((ζ ^ n : kˣ) : k)) := by sorry
lemma mul_zpow_step {k : Type u} [Field k] (ζ : kˣ) (n : ℤ) :
    (ζ : k) * ((ζ ^ n : kˣ) : k) + 0 = ((ζ ^ (n + 1) : kˣ) : k) := by sorry
def multiplicative {k : Type u} [Field k] (ζ : kˣ) (hζ : ¬ IsOfFinOrder ζ) : ShiftParams k where
  α := ζ
  β := 0
  σ := fun n => ((ζ ^ n : kˣ) : k)
  σ_injective := zpow_injective_of_not_isOfFinOrder hζ
  σ_step := mul_zpow_step ζ
end ShiftParams
section ShiftLeavittDef
variable {k : Type u} [Field k]
structure IsShiftLeavittTuple (P : ShiftParams k) {B : Type*} [Ring B] [Algebra k B]
    (q₀ q₁ p₀ p₁ z : B) : Prop where
  p₀_q₁ : p₀ * q₁ = 0
  p₁_q₀ : p₁ * q₀ = 0
  p₀_q₀_eq : p₀ * q₀ = p₁ * q₁
  q₀_p₀_q₀ : q₀ * p₀ * q₀ = q₀
  p₀_q₀_p₀ : p₀ * q₀ * p₀ = p₀
  q₁_p₁_q₁ : q₁ * p₁ * q₁ = q₁
  p₁_q₁_p₁ : p₁ * q₁ * p₁ = p₁
  z_q₀ : z * q₀ = q₀ * (algebraMap k B (P.α : k) * z + algebraMap k B P.β)
  z_q₁ : z * q₁ = q₁ * (algebraMap k B (P.α : k) * z + algebraMap k B P.β)
  z_p₀ : z * p₀ = p₀ * (algebraMap k B ((P.α⁻¹ : kˣ) : k) * (z - algebraMap k B P.β))
  z_p₁ : z * p₁ = p₁ * (algebraMap k B ((P.α⁻¹ : kˣ) : k) * (z - algebraMap k B P.β))
  z_leaf : (z - algebraMap k B (P.σ 0)) * (1 - p₀ * q₀) = 0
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
noncomputable def shiftLeavittRelSet (P : ShiftParams k) : Finset (FreeAlgebra k (Fin 5)) :=
  let : DecidableEq (FreeAlgebra k (Fin 5)) := Classical.decEq _
  Finset.univ.image (shiftLeavittRel P)
noncomputable def shiftLeavittIdeal (P : ShiftParams k) : TwoSidedIdeal (FreeAlgebra k (Fin 5)) :=
  TwoSidedIdeal.span (↑(shiftLeavittRelSet P) : Set (FreeAlgebra k (Fin 5)))
abbrev ShiftLeavitt (P : ShiftParams k) : Type u :=
  (shiftLeavittIdeal P).ringCon.Quotient
abbrev TruncatedLeavitt (k : Type u) [Field k] [CharZero k] : Type u :=
  ShiftLeavitt (ShiftParams.additive k)
abbrev MultTruncatedLeavitt {k : Type u} [Field k] (ζ : kˣ) (hζ : ¬ IsOfFinOrder ζ) : Type u :=
  ShiftLeavitt (ShiftParams.multiplicative ζ hζ)
end ShiftLeavittDef
namespace ShiftLeavitt
variable {k : Type u} [Field k] (P : ShiftParams k)
noncomputable def mkAlgHom : FreeAlgebra k (Fin 5) →ₐ[k] ShiftLeavitt P where
  toRingHom := (shiftLeavittIdeal P).ringCon.mk'
  commutes' _ := rfl
theorem isFinitelyPresented : IsFinitelyPresented k (ShiftLeavitt P) := by sorry
noncomputable def q₀ : ShiftLeavitt P := mkAlgHom P (FreeAlgebra.ι k 0)
noncomputable def q₁ : ShiftLeavitt P := mkAlgHom P (FreeAlgebra.ι k 1)
noncomputable def p₀ : ShiftLeavitt P := mkAlgHom P (FreeAlgebra.ι k 2)
noncomputable def p₁ : ShiftLeavitt P := mkAlgHom P (FreeAlgebra.ι k 3)
noncomputable def z : ShiftLeavitt P := mkAlgHom P (FreeAlgebra.ι k 4)
noncomputable def qGen : Bool → ShiftLeavitt P
  | false => q₀ P
  | true => q₁ P
noncomputable def pGen : Bool → ShiftLeavitt P
  | false => p₀ P
  | true => p₁ P
noncomputable def rootIdem : ShiftLeavitt P := 1 - q₀ P * p₀ P - q₁ P * p₁ P
noncomputable def qWord : List Bool → ShiftLeavitt P
  | [] => 1
  | b :: w => qGen P b * qWord w
noncomputable def pWord : List Bool → ShiftLeavitt P
  | [] => 1
  | b :: w => pWord w * pGen P b
noncomputable def specPolynomial (N : ℕ) : k[X] :=
  ∏ j ∈ Finset.range N, (Polynomial.X - Polynomial.C (P.σ (-(j : ℤ))))
noncomputable def specPoly (N : ℕ) : ShiftLeavitt P :=
  Polynomial.aeval (z P) (specPolynomial P N)
theorem isTuple_generators : IsShiftLeavittTuple P (q₀ P) (q₁ P) (p₀ P) (p₁ P) (z P) := by sorry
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
      FreeAlgebra.lift k (tupleFn bq₀ bq₁ bp₀ bp₁ bz) y := by sorry
lemma lift_map_mul {P : ShiftParams k} {B : Type*} [Ring B] [Algebra k B]
    {bq₀ bq₁ bp₀ bp₁ bz : B} (h : IsShiftLeavittTuple P bq₀ bq₁ bp₀ bp₁ bz)
    (a b : ShiftLeavitt P) :
    Quotient.lift (FreeAlgebra.lift k (tupleFn bq₀ bq₁ bp₀ bp₁ bz))
        (freeLift_respects_ringCon h) (a * b) =
      Quotient.lift (FreeAlgebra.lift k (tupleFn bq₀ bq₁ bp₀ bp₁ bz))
        (freeLift_respects_ringCon h) a *
      Quotient.lift (FreeAlgebra.lift k (tupleFn bq₀ bq₁ bp₀ bp₁ bz))
        (freeLift_respects_ringCon h) b := by sorry
lemma lift_map_add {P : ShiftParams k} {B : Type*} [Ring B] [Algebra k B]
    {bq₀ bq₁ bp₀ bp₁ bz : B} (h : IsShiftLeavittTuple P bq₀ bq₁ bp₀ bp₁ bz)
    (a b : ShiftLeavitt P) :
    Quotient.lift (FreeAlgebra.lift k (tupleFn bq₀ bq₁ bp₀ bp₁ bz))
        (freeLift_respects_ringCon h) (a + b) =
      Quotient.lift (FreeAlgebra.lift k (tupleFn bq₀ bq₁ bp₀ bp₁ bz))
        (freeLift_respects_ringCon h) a +
      Quotient.lift (FreeAlgebra.lift k (tupleFn bq₀ bq₁ bp₀ bp₁ bz))
        (freeLift_respects_ringCon h) b := by sorry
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
theorem induction_on {P : ShiftParams k} {motive : ShiftLeavitt P → Prop}
    (scalar : ∀ c : k, motive (algebraMap k (ShiftLeavitt P) c))
    (hq₀ : motive (q₀ P)) (hq₁ : motive (q₁ P))
    (hp₀ : motive (p₀ P)) (hp₁ : motive (p₁ P)) (hz : motive (z P))
    (mul : ∀ a b, motive a → motive b → motive (a * b))
    (add : ∀ a b, motive a → motive b → motive (a + b))
    (a : ShiftLeavitt P) : motive a := by sorry
end ShiftLeavitt
section TreeModules
def TreeNode (m : ℕ) : Type :=
  { w : List Bool // w.length < m }
def listOfFinFn : ∀ d : ℕ, (Fin d → Bool) → List Bool
  | 0, _ => []
  | d + 1, f => f 0 :: listOfFinFn d (fun i => f i.succ)
lemma length_listOfFinFn (d : ℕ) (f : Fin d → Bool) :
    (listOfFinFn d f).length = d := by sorry
def finFnOfList : ∀ w : List Bool, Fin w.length → Bool
  | [], i => Fin.elim0 i
  | b :: w, i => Fin.cases b (finFnOfList w) i
lemma listOfFinFn_finFnOfList (w : List Bool) :
    listOfFinFn w.length (finFnOfList w) = w := by sorry
lemma treeNodeEquivSigma_right_inv (m : ℕ) (s : Σ d : Fin m, (Fin d.1 → Bool)) :
    (⟨⟨(listOfFinFn s.1.1 s.2).length, (length_listOfFinFn s.1.1 s.2).trans_lt s.1.2⟩,
      finFnOfList (listOfFinFn s.1.1 s.2)⟩ : Σ d : Fin m, (Fin d.1 → Bool)) = s := by sorry
def treeNodeEquivSigma (m : ℕ) : TreeNode m ≃ Σ d : Fin m, (Fin d.1 → Bool) where
  toFun u := ⟨⟨u.1.length, u.2⟩, finFnOfList u.1⟩
  invFun s := ⟨listOfFinFn s.1.1 s.2, (length_listOfFinFn s.1.1 s.2).trans_lt s.1.2⟩
  left_inv u := Subtype.ext (listOfFinFn_finFnOfList u.1)
  right_inv := treeNodeEquivSigma_right_inv m
instance instDecidableEqTreeNode (m : ℕ) : DecidableEq (TreeNode m) :=
  inferInstanceAs (DecidableEq { w : List Bool // w.length < m })
instance instFintypeTreeNode (m : ℕ) : Fintype (TreeNode m) :=
  Fintype.ofEquiv (Σ d : Fin m, (Fin d.1 → Bool)) (treeNodeEquivSigma m).symm
theorem card_treeNode (m : ℕ) : Fintype.card (TreeNode m) = 2 ^ m - 1 := by sorry
abbrev TreeSpace (k : Type u) (m : ℕ) : Type u :=
  TreeNode m → k
def treeQFun (k : Type u) [Field k] (m : ℕ) (b : Bool) (f : TreeSpace k m) : TreeNode m → k
  | ⟨[], _⟩ => 0
  | ⟨b' :: w, hu⟩ => if b' = b then f ⟨w, Nat.lt_of_succ_lt hu⟩ else 0
lemma treeQFun_add (k : Type u) [Field k] (m : ℕ) (b : Bool) (f g : TreeSpace k m) :
    treeQFun k m b (f + g) = treeQFun k m b f + treeQFun k m b g := by sorry
lemma treeQFun_smul (k : Type u) [Field k] (m : ℕ) (b : Bool) (c : k) (f : TreeSpace k m) :
    treeQFun k m b (c • f) = c • treeQFun k m b f := by sorry
def treeQOp (k : Type u) [Field k] (m : ℕ) (b : Bool) : Module.End k (TreeSpace k m) where
  toFun := treeQFun k m b
  map_add' := treeQFun_add k m b
  map_smul' := treeQFun_smul k m b
def treePFun (k : Type u) [Field k] (m : ℕ) (b : Bool) (f : TreeSpace k m) (u : TreeNode m) : k :=
  if h : u.1.length + 1 < m then f ⟨b :: u.1, h⟩ else 0
lemma treePFun_add (k : Type u) [Field k] (m : ℕ) (b : Bool) (f g : TreeSpace k m) :
    treePFun k m b (f + g) = treePFun k m b f + treePFun k m b g := by sorry
lemma treePFun_smul (k : Type u) [Field k] (m : ℕ) (b : Bool) (c : k) (f : TreeSpace k m) :
    treePFun k m b (c • f) = c • treePFun k m b f := by sorry
def treePOp (k : Type u) [Field k] (m : ℕ) (b : Bool) : Module.End k (TreeSpace k m) where
  toFun := treePFun k m b
  map_add' := treePFun_add k m b
  map_smul' := treePFun_smul k m b
lemma treeZOp_add {k : Type u} [Field k] (P : ShiftParams k) (m : ℕ) (f g : TreeSpace k m) :
    (fun u : TreeNode m => P.σ ((u.1.length : ℤ) - ((m : ℤ) - 1)) * (f + g) u) =
      (fun u => P.σ ((u.1.length : ℤ) - ((m : ℤ) - 1)) * f u) +
      (fun u => P.σ ((u.1.length : ℤ) - ((m : ℤ) - 1)) * g u) := by sorry
lemma treeZOp_smul {k : Type u} [Field k] (P : ShiftParams k) (m : ℕ) (c : k)
    (f : TreeSpace k m) :
    (fun u : TreeNode m => P.σ ((u.1.length : ℤ) - ((m : ℤ) - 1)) * (c • f) u) =
      c • (fun u => P.σ ((u.1.length : ℤ) - ((m : ℤ) - 1)) * f u) := by sorry
def treeZOp {k : Type u} [Field k] (P : ShiftParams k) (m : ℕ) :
    Module.End k (TreeSpace k m) where
  toFun f u := P.σ ((u.1.length : ℤ) - ((m : ℤ) - 1)) * f u
  map_add' := treeZOp_add P m
  map_smul' := treeZOp_smul P m
lemma isTuple_treeOps {k : Type u} [Field k] (P : ShiftParams k) (m : ℕ) :
    IsShiftLeavittTuple P (treeQOp k m false) (treeQOp k m true)
      (treePOp k m false) (treePOp k m true) (treeZOp P m) := by sorry
noncomputable def treeRep {k : Type u} [Field k] (P : ShiftParams k) (m : ℕ) :
    ShiftLeavitt P →ₐ[k] Module.End k (TreeSpace k m) :=
  ShiftLeavitt.liftAlgHom (isTuple_treeOps P m)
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
noncomputable def treeModuleCat {k : Type u} [Field k] (P : ShiftParams k) (m : ℕ) :
    ModuleCat.{u} (ShiftLeavitt P) :=
  ModuleCat.of (ShiftLeavitt P) (TreeModule P m)
noncomputable def treeBasis (k : Type u) [Field k] (m : ℕ) (u : TreeNode m) : TreeSpace k m :=
  Pi.single u 1
section TreeModuleProps
variable {k : Type u} [Field k] (P : ShiftParams k)
theorem finrank_treeModule (m : ℕ) : Module.finrank k (TreeModule P m) = 2 ^ m - 1 := by sorry
theorem treeRep_matrixUnit {m : ℕ} (hm : 1 ≤ m) (u v x : TreeNode m) :
    treeRep P m (ShiftLeavitt.qWord P u.1 * ShiftLeavitt.rootIdem P * ShiftLeavitt.pWord P v.1)
        (treeBasis k m x) =
      if x = v then treeBasis k m u else 0 := by sorry
theorem treeRep_surjective {m : ℕ} (hm : 1 ≤ m) :
    Function.Surjective (treeRep P m) := by sorry
theorem isSimpleModule_treeModule {m : ℕ} (hm : 1 ≤ m) :
    IsSimpleModule (ShiftLeavitt P) (TreeModule P m) := by sorry
theorem treeModule_end_eq_smul {m : ℕ} (hm : 1 ≤ m)
    (φ : Module.End (ShiftLeavitt P) (TreeModule P m)) :
    ∃ c : k, ∀ f : TreeModule P m, φ f = c • f := by sorry
theorem isFiniteDimensional_and_indecomposable_treeModuleCat {m : ℕ} (hm : 1 ≤ m) :
    IsFiniteDimensional k (treeModuleCat P m) ∧ IsIndecomposableModule (treeModuleCat P m)
  := by sorry
theorem treeModule_nonempty_equiv_iff {m₁ m₂ : ℕ} :
    Nonempty (treeModuleCat P m₁ ≃ₗ[ShiftLeavitt P] treeModuleCat P m₂) ↔ m₁ = m₂ := by sorry
theorem hasInfiniteRepresentationType : HasInfiniteRepresentationType k (ShiftLeavitt P) := by sorry
end TreeModuleProps
end TreeModules
section SpectralAnnihilation
variable {k : Type u} [Field k] (P : ShiftParams k)
theorem specPoly_pow_annihilate_of_divisionRing {D : Type*} [DivisionRing D]
    {V : Type*} [AddCommGroup V] [Module (ShiftLeavitt P) V] [Module D V]
    [SMulCommClass (ShiftLeavitt P) D V] [FiniteDimensional D V] (v : V) :
    ShiftLeavitt.specPoly P (max (Module.finrank D V) 1) ^
        (max (Module.finrank D V) 1) • v = 0 := by sorry
theorem specPoly_pow_annihilate_of_compositionSeries {E : Type*} [Ring E]
    {M : Type*} [AddCommGroup M] [Module (ShiftLeavitt P) M] [Module E M]
    [SMulCommClass (ShiftLeavitt P) E M]
    (cs : CompositionSeries (Submodule E M)) (hhead : cs.head = ⊥) (hlast : cs.last = ⊤)
    (x : M) :
    ShiftLeavitt.specPoly P (max cs.length 1) ^ (max cs.length 1 * max cs.length 1) • x = 0
  := by sorry
end SpectralAnnihilation
section EndofiniteClassification
variable {k : Type u} [Field k] (P : ShiftParams k)
theorem specPoly_annihilate_of_pow_annihilate {M : Type*} [AddCommGroup M]
    [Module (ShiftLeavitt P) M] {N R : ℕ}
    (hkill : ∀ x : M, ShiftLeavitt.specPoly P N ^ R • x = 0) (x : M) :
    ShiftLeavitt.specPoly P N • x = 0 := by sorry
theorem specPoly_annihilate_of_endofinite {M : Type*} [AddCommGroup M]
    [Module (ShiftLeavitt P) M] (hfl : IsFiniteLength (Module.End (ShiftLeavitt P) M) M) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ x : M, ShiftLeavitt.specPoly P N • x = 0 := by sorry
def RootSpace (P : ShiftParams k) (M : Type v) [AddCommGroup M] [Module (ShiftLeavitt P) M]
    (t : ℕ) : Type v :=
  { x : M // ShiftLeavitt.z P • x = algebraMap k (ShiftLeavitt P) (P.σ (-(t : ℤ))) • x ∧
    ShiftLeavitt.rootIdem P • x = x }
section RootSpaceAlgebra
variable {P} {M : Type v} [AddCommGroup M] [Module (ShiftLeavitt P) M]
lemma rootSpace_zero (t : ℕ) :
    ShiftLeavitt.z P • (0 : M) = algebraMap k (ShiftLeavitt P) (P.σ (-(t : ℤ))) • (0 : M) ∧
      ShiftLeavitt.rootIdem P • (0 : M) = 0 := by sorry
lemma rootSpace_add {t : ℕ} {x y : M}
    (hx : ShiftLeavitt.z P • x = algebraMap k (ShiftLeavitt P) (P.σ (-(t : ℤ))) • x ∧
      ShiftLeavitt.rootIdem P • x = x)
    (hy : ShiftLeavitt.z P • y = algebraMap k (ShiftLeavitt P) (P.σ (-(t : ℤ))) • y ∧
      ShiftLeavitt.rootIdem P • y = y) :
    ShiftLeavitt.z P • (x + y) = algebraMap k (ShiftLeavitt P) (P.σ (-(t : ℤ))) • (x + y) ∧
      ShiftLeavitt.rootIdem P • (x + y) = x + y := by sorry
lemma rootSpace_neg {t : ℕ} {x : M}
    (hx : ShiftLeavitt.z P • x = algebraMap k (ShiftLeavitt P) (P.σ (-(t : ℤ))) • x ∧
      ShiftLeavitt.rootIdem P • x = x) :
    ShiftLeavitt.z P • (-x) = algebraMap k (ShiftLeavitt P) (P.σ (-(t : ℤ))) • (-x) ∧
      ShiftLeavitt.rootIdem P • (-x) = -x := by sorry
lemma rootSpace_smul {t : ℕ} (c : k) {x : M}
    (hx : ShiftLeavitt.z P • x = algebraMap k (ShiftLeavitt P) (P.σ (-(t : ℤ))) • x ∧
      ShiftLeavitt.rootIdem P • x = x) :
    ShiftLeavitt.z P • (algebraMap k (ShiftLeavitt P) c • x) =
        algebraMap k (ShiftLeavitt P) (P.σ (-(t : ℤ))) •
          (algebraMap k (ShiftLeavitt P) c • x) ∧
      ShiftLeavitt.rootIdem P • (algebraMap k (ShiftLeavitt P) c • x) =
        algebraMap k (ShiftLeavitt P) c • x := by sorry
lemma rootSpace_nsmul {t : ℕ} (n : ℕ) (x : RootSpace P M t) :
    ShiftLeavitt.z P • (n • x.1) =
        algebraMap k (ShiftLeavitt P) (P.σ (-(t : ℤ))) • (n • x.1) ∧
      ShiftLeavitt.rootIdem P • (n • x.1) = n • x.1 := by sorry
lemma rootSpace_zsmul {t : ℕ} (n : ℤ) (x : RootSpace P M t) :
    ShiftLeavitt.z P • (n • x.1) =
        algebraMap k (ShiftLeavitt P) (P.σ (-(t : ℤ))) • (n • x.1) ∧
      ShiftLeavitt.rootIdem P • (n • x.1) = n • x.1 := by sorry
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
    (⟨algebraMap k (ShiftLeavitt P) 1 • x.1, rootSpace_smul 1 x.2⟩ : RootSpace P M t) = x
  := by sorry
lemma rootSpace_zero_smul {t : ℕ} (x : RootSpace P M t) :
    (⟨algebraMap k (ShiftLeavitt P) 0 • x.1, rootSpace_smul 0 x.2⟩ : RootSpace P M t) =
      (0 : RootSpace P M t) := by sorry
lemma rootSpace_mul_smul {t : ℕ} (c₁ c₂ : k) (x : RootSpace P M t) :
    (⟨algebraMap k (ShiftLeavitt P) (c₁ * c₂) • x.1, rootSpace_smul (c₁ * c₂) x.2⟩ :
      RootSpace P M t) =
      ⟨algebraMap k (ShiftLeavitt P) c₁ • (algebraMap k (ShiftLeavitt P) c₂ • x.1),
        rootSpace_smul c₁ (rootSpace_smul c₂ x.2)⟩ := by sorry
lemma rootSpace_add_smul {t : ℕ} (c₁ c₂ : k) (x : RootSpace P M t) :
    (⟨algebraMap k (ShiftLeavitt P) (c₁ + c₂) • x.1, rootSpace_smul (c₁ + c₂) x.2⟩ :
      RootSpace P M t) =
      ⟨algebraMap k (ShiftLeavitt P) c₁ • x.1 + algebraMap k (ShiftLeavitt P) c₂ • x.1,
        rootSpace_add (rootSpace_smul c₁ x.2) (rootSpace_smul c₂ x.2)⟩ := by sorry
noncomputable instance instModuleRootSpace (t : ℕ) : Module k (RootSpace P M t) where
  smul c x := ⟨algebraMap k (ShiftLeavitt P) c • x.1, rootSpace_smul c x.2⟩
  one_smul := rootSpace_one_smul
  mul_smul := rootSpace_mul_smul
  smul_zero _ := Subtype.ext (smul_zero _)
  smul_add _ x y := Subtype.ext (smul_add _ x.1 y.1)
  add_smul := rootSpace_add_smul
  zero_smul := rootSpace_zero_smul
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
      (fun u => ∑ v : TreeNode m, treeRep P m a (treeBasis k m v) u • g₂ v) := by sorry
lemma treeIsoAct_map_smul {m : ℕ} {V : Type v} [AddCommGroup V] [Module k V]
    (a : ShiftLeavitt P) (c : k) (g : TreeIsotypic P m V) :
    (fun u => ∑ v : TreeNode m, treeRep P m a (treeBasis k m v) u • (c • g) v) =
      c • (fun u => ∑ v : TreeNode m, treeRep P m a (treeBasis k m v) u • g v) := by sorry
noncomputable def treeIsoAct {m : ℕ} {V : Type v} [AddCommGroup V] [Module k V]
    (a : ShiftLeavitt P) : Module.End k (TreeIsotypic P m V) where
  toFun g u := ∑ v : TreeNode m, treeRep P m a (treeBasis k m v) u • g v
  map_add' := treeIsoAct_map_add a
  map_smul' := treeIsoAct_map_smul a
lemma treeIsoAct_algHom_mul {m : ℕ} {V : Type v} [AddCommGroup V] [Module k V]
    (a b : ShiftLeavitt P) :
    treeIsoAct (P := P) (m := m) (V := V) (a * b) =
      treeIsoAct (P := P) a * treeIsoAct (P := P) b := by sorry
lemma treeIsoAct_algHom_one {m : ℕ} {V : Type v} [AddCommGroup V] [Module k V] :
    treeIsoAct (P := P) (m := m) (V := V) 1 = 1 := by sorry
lemma treeIsoAct_algHom_add {m : ℕ} {V : Type v} [AddCommGroup V] [Module k V]
    (a b : ShiftLeavitt P) :
    treeIsoAct (P := P) (m := m) (V := V) (a + b) =
      treeIsoAct (P := P) a + treeIsoAct (P := P) b := by sorry
lemma treeIsoAct_algHom_zero {m : ℕ} {V : Type v} [AddCommGroup V] [Module k V] :
    treeIsoAct (P := P) (m := m) (V := V) 0 = 0 := by sorry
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
end RootSpaceAlgebra
theorem isSemisimpleModule_of_specPoly_annihilate {M : Type u} [AddCommGroup M]
    [Module (ShiftLeavitt P) M] {N : ℕ}
    (hkill : ∀ x : M, ShiftLeavitt.specPoly P N • x = 0) :
    IsSemisimpleModule (ShiftLeavitt P) M := by sorry
theorem isSemisimpleModule_of_endofinite {M : Type u} [AddCommGroup M]
    [Module (ShiftLeavitt P) M] (hfl : IsFiniteLength (Module.End (ShiftLeavitt P) M) M) :
    IsSemisimpleModule (ShiftLeavitt P) M := by sorry
theorem exists_treeModule_equiv_of_indecomposable_specPoly {M : ModuleCat.{u} (ShiftLeavitt P)}
    (hind : IsIndecomposableModule M) {N : ℕ}
    (hkill : ∀ x : M, ShiftLeavitt.specPoly P N • x = 0) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ N ∧ Nonempty (treeModuleCat P m ≃ₗ[ShiftLeavitt P] M) := by sorry
theorem isEndofinite_of_isFiniteDimensional {A : Type u} [Ring A] [Algebra k A]
    (M : ModuleCat.{u} A) (hfd : IsFiniteDimensional k M) :
    IsFiniteLength (Module.End A M) M := by sorry
theorem indecomposable_endofinite_iff (M : ModuleCat.{u} (ShiftLeavitt P)) :
    (IsIndecomposableModule M ∧ IsFiniteLength (Module.End (ShiftLeavitt P) M) M) ↔
      ∃ m : ℕ, 1 ≤ m ∧ Nonempty (treeModuleCat P m ≃ₗ[ShiftLeavitt P] M) := by sorry
theorem not_exists_genericModule_shiftLeavitt :
    ¬ ∃ M : ModuleCat.{u} (ShiftLeavitt P), IsGenericModule k M := by sorry
theorem isSemisimpleModule_of_isFiniteDimensional (M : ModuleCat.{u} (ShiftLeavitt P))
    (hfd : IsFiniteDimensional k M) : IsSemisimpleModule (ShiftLeavitt P) M := by sorry
theorem finiteDimensional_shortExact_splits {U X : ModuleCat.{u} (ShiftLeavitt P)}
    (hX : IsFiniteDimensional k X) (ι : U →ₗ[ShiftLeavitt P] X) (hι : Function.Injective ι) :
    ∃ r : X →ₗ[ShiftLeavitt P] U, r.comp ι = LinearMap.id := by sorry
theorem finiteDimensional_indecomposable_iff (M : ModuleCat.{u} (ShiftLeavitt P)) :
    (IsFiniteDimensional k M ∧ IsIndecomposableModule M) ↔
      ∃ m : ℕ, 1 ≤ m ∧ Nonempty (treeModuleCat P m ≃ₗ[ShiftLeavitt P] M) := by sorry
theorem finiteDimensional_indecomposable_unique {M₁ M₂ : ModuleCat.{u} (ShiftLeavitt P)}
    (h₁ : IsFiniteDimensional k M₁ ∧ IsIndecomposableModule M₁)
    (h₂ : IsFiniteDimensional k M₂ ∧ IsIndecomposableModule M₂)
    (hdim : @Module.finrank k M₁ _ _ (Module.compHom M₁ (algebraMap k (ShiftLeavitt P))) =
      @Module.finrank k M₂ _ _ (Module.compHom M₂ (algebraMap k (ShiftLeavitt P)))) :
    Nonempty (M₁ ≃ₗ[ShiftLeavitt P] M₂) := by sorry
theorem not_isStronglyUnbounded_shiftLeavitt : ¬ IsStronglyUnbounded k (ShiftLeavitt P) := by sorry
end EndofiniteClassification
section StructuralAndOre
section ShiftLeavittRingProps
variable {k : Type u} [Field k] (P : ShiftParams k)
theorem not_isNoetherianRing_shiftLeavitt : ¬ IsNoetherianRing (ShiftLeavitt P) := by sorry
theorem not_isNoetherianRing_mop_shiftLeavitt : ¬ IsNoetherianRing (ShiftLeavitt P)ᵐᵒᵖ := by sorry
theorem card_shiftLeavittRelSet : (shiftLeavittRelSet P).card = 12 := by sorry
theorem not_finiteDimensional_shiftLeavitt : ¬ FiniteDimensional k (ShiftLeavitt P) := by sorry
theorem no_polynomial_identity_shiftLeavitt {r : ℕ} (f : FreeAlgebra k (Fin r))
    (hvanish : ∀ a : Fin r → ShiftLeavitt P, FreeAlgebra.lift k a f = 0) :
    f = 0 := by sorry
theorem endCompositionSeries_treeModule {m : ℕ} (hm : 1 ≤ m) :
    (∃ cs : CompositionSeries
        (Submodule (Module.End (ShiftLeavitt P) (TreeModule P m)) (TreeModule P m)),
        cs.head = ⊥ ∧ cs.last = ⊤ ∧ cs.length = 2 ^ m - 1) ∧
    (∀ cs : CompositionSeries
        (Submodule (Module.End (ShiftLeavitt P) (TreeModule P m)) (TreeModule P m)),
        cs.head = ⊥ → cs.last = ⊤ → cs.length = 2 ^ m - 1) := by sorry
theorem isEndofinite_iff_exists_specPoly_annihilate {M : Type v} [AddCommGroup M]
    [Module (ShiftLeavitt P) M] :
    IsFiniteLength (Module.End (ShiftLeavitt P) M) M ↔
      ∃ N : ℕ, ∀ x : M, ShiftLeavitt.specPoly P N • x = 0 := by sorry
theorem two_pow_sub_one_le_endCompositionSeries_length {M : Type v} [AddCommGroup M]
    [Module (ShiftLeavitt P) M]
    (cs : CompositionSeries (Submodule (Module.End (ShiftLeavitt P) M) M))
    (hhead : cs.head = ⊥) (hlast : cs.last = ⊤) {t : ℕ}
    (hnt : Nontrivial (RootSpace P M t)) :
    2 ^ (t + 1) - 1 ≤ cs.length := by sorry
end ShiftLeavittRingProps
section OreDomainConverse
variable (k A : Type u) [Field k] [Ring A] [Algebra k A]
theorem isSimpleModule_end_oreDivisionRing [Nontrivial A] [NoZeroDivisors A]
    [OreLocalization.OreSet A⁰] :
    IsSimpleModule (Module.End A A[A⁰⁻¹]) A[A⁰⁻¹] := by sorry
theorem exists_genericModule_of_leftOreDomain [Nontrivial A] [NoZeroDivisors A]
    [OreLocalization.OreSet A⁰] (hinf : ¬ FiniteDimensional k A) :
    ∃ M : ModuleCat.{u} A, IsGenericModule k M ∧
      IsSimpleModule (Module.End A M) M := by sorry
theorem nonempty_leftOreSet_of_isNoetherian_domain [Nontrivial A] [NoZeroDivisors A]
    [IsNoetherianRing A] : Nonempty (OreLocalization.OreSet A⁰) := by sorry
theorem exists_genericModule_of_isNoetherian_domain [Nontrivial A] [NoZeroDivisors A]
    [IsNoetherianRing A] (hinf : ¬ FiniteDimensional k A) :
    ∃ M : ModuleCat.{u} A, IsGenericModule k M ∧
      IsSimpleModule (Module.End A M) M := by sorry
theorem exists_genericModule_of_commDomain (R : Type u) [CommRing R] [IsDomain R] [Algebra k R]
    (hinf : ¬ FiniteDimensional k R) :
    ∃ M : ModuleCat.{u} R, IsGenericModule k M ∧
      IsSimpleModule (Module.End R M) M := by sorry
end OreDomainConverse
end StructuralAndOre
section MainTheorems
theorem isLocallyFiniteField_iff (k : Type u) [Field k] :
    IsLocallyFiniteField k ↔
      ∃ (p : ℕ) (_ : Fact p.Prime) (_ : Algebra (ZMod p) k),
        Algebra.IsAlgebraic (ZMod p) k := by sorry
theorem not_isLocallyFiniteField_of_charZero (k : Type u) [Field k] [CharZero k] :
    ¬ IsLocallyFiniteField k := by sorry
theorem infinite_of_not_isLocallyFiniteField {k : Type u} [Field k]
    (hk : ¬ IsLocallyFiniteField k) : Infinite k := by sorry
theorem counterexample_shiftLeavitt {k : Type u} [Field k] (P : ShiftParams k) :
    IsFinitelyPresented k (ShiftLeavitt P) ∧
      HasInfiniteRepresentationType k (ShiftLeavitt P) ∧
      ¬ ∃ M : ModuleCat.{u} (ShiftLeavitt P), IsGenericModule k M := by sorry
theorem counterexample_truncatedLeavitt (k : Type u) [Field k] [CharZero k] :
    IsFinitelyPresented k (TruncatedLeavitt k) ∧
      HasInfiniteRepresentationType k (TruncatedLeavitt k) ∧
      ¬ ∃ M : ModuleCat.{u} (TruncatedLeavitt k), IsGenericModule k M := by sorry
theorem counterexample_multTruncatedLeavitt {k : Type u} [Field k] (ζ : kˣ)
    (hζ : ¬ IsOfFinOrder ζ) :
    IsFinitelyPresented k (MultTruncatedLeavitt ζ hζ) ∧
      HasInfiniteRepresentationType k (MultTruncatedLeavitt ζ hζ) ∧
      ¬ ∃ M : ModuleCat.{u} (MultTruncatedLeavitt ζ hζ), IsGenericModule k M := by sorry
theorem exists_counterexample_of_not_locallyFinite (k : Type u) [Field k]
    (hk : ¬ IsLocallyFiniteField k) :
    ∃ (A : Type u) (_ : Ring A) (_ : Algebra k A),
      IsFinitelyPresented k A ∧
      HasInfiniteRepresentationType k A ∧
      ¬ ∃ M : ModuleCat.{u} A, IsGenericModule k M := by sorry
theorem counterexample_ratFunc_zmod (p : ℕ) [Fact p.Prime] :
    CharP (RatFunc (ZMod p)) p ∧
      Infinite (RatFunc (ZMod p)) ∧
      ∃ (A : Type) (_ : Ring A) (_ : Algebra (RatFunc (ZMod p)) A),
        IsFinitelyPresented (RatFunc (ZMod p)) A ∧
        HasInfiniteRepresentationType (RatFunc (ZMod p)) A ∧
        ¬ ∃ M : ModuleCat.{0} A, IsGenericModule (RatFunc (ZMod p)) M := by sorry
theorem counterexample_algClosure_ratFunc_zmod (p : ℕ) [Fact p.Prime] :
    IsAlgClosed (AlgebraicClosure (RatFunc (ZMod p))) ∧
      CharP (AlgebraicClosure (RatFunc (ZMod p))) p ∧
      Infinite (AlgebraicClosure (RatFunc (ZMod p))) ∧
      ∃ (A : Type) (_ : Ring A) (_ : Algebra (AlgebraicClosure (RatFunc (ZMod p))) A),
        IsFinitelyPresented (AlgebraicClosure (RatFunc (ZMod p))) A ∧
        HasInfiniteRepresentationType (AlgebraicClosure (RatFunc (ZMod p))) A ∧
        ¬ ∃ M : ModuleCat.{0} A,
            IsGenericModule (AlgebraicClosure (RatFunc (ZMod p))) M := by sorry
theorem not_main :
    ¬ (∀ (k A : Type u) [Field k] [Infinite k] [Ring A] [Algebra k A],
      IsFinitelyPresented k A →
      (∃ M : ℕ → ModuleCat.{u} A,
        (∀ i, IsFiniteDimensional k (M i) ∧ IsIndecomposableModule (M i)) ∧
        ∀ i j, i ≠ j → IsEmpty (M i ≃ₗ[A] M j)) →
      ∃ M : ModuleCat.{u} A, IsIndecomposableModule M ∧
        ¬ IsFiniteDimensional k M ∧ IsFiniteLength (Module.End A M) M) := by sorry
end MainTheorems
end Mathoverflow500099

end
