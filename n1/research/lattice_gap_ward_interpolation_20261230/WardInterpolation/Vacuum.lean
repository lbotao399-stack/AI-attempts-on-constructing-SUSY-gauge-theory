import WardInterpolation.Tail
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Recover the scalar from an empty-word probe

The algebraic extension used below is evaluated only on constant classes
after fitting. No summation procedure on divergent data is assumed.
-/

noncomputable section

open Filter
open scoped Topology

namespace WardInterpolation

abbrev Raw := Site → ℂ
abbrev Value := GermSpace ℂ
abbrev readArray := germ ℂ

def constants : ℂ →ₗ[ℂ] Value where
  toFun c := readArray (fun _ => c)
  map_add' c d := map_add readArray (fun _ => c) (fun _ => d)
  map_smul' c d := map_smul readArray c (fun _ => d)

theorem constants_injective : Function.Injective constants := by
  intro c d e
  have h : Tendsto (fun _ : Site => c - d) tailFilter (𝓝 0) :=
    (germ_eq (f := fun _ => c) (g := fun _ => d)).mp e
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds h)

def scalar : Value →ₗ[ℂ] ℂ :=
  (constants.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr constants_injective)).choose

theorem scalar_constant (c : ℂ) : scalar (constants c) = c :=
  LinearMap.congr_fun (constants.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr constants_injective)).choose_spec c

variable {L I : Type*} [AddCommGroup L] [Module ℂ L]

/-- A label is inserted beside a fixed spectator. The spectator itself
is allowed to be unbounded on the ordered tail. -/
structure Observations (L I : Type*) [AddCommGroup L] [Module ℂ L] where
  insert : I → L →ₗ[ℂ] Raw
  word : I → Raw

/-- One reference (empty spectator) and the flux beside a spectator. -/
structure Current (L I : Type*) [AddCommGroup L] [Module ℂ L] where
  anchor : I → L →ₗ[ℂ] Raw
  flux : I → L →ₗ[ℂ] Raw

variable (A : Observations L I) (J : Current L I)

/-- The first component is zero by the exact one-point centering.
Only the rank of inserted observations is charged to the probe count. -/
def observe : L →ₗ[ℂ] (I → Value × Value) :=
  LinearMap.pi fun p => (0 : L →ₗ[ℂ] Value).prod (readArray.comp (A.insert p))

/-- Subtract the line `c ↦ (const c, c • word)` *after* passing to exact
classes. The first component keeps the scalar convergence obligation. -/
def correct : L →ₗ[ℂ] (I → Value × Value) :=
  LinearMap.pi fun p =>
    let C := readArray.comp (J.anchor p)
    let c := scalar.comp C
    (C - constants.comp c).prod
      (readArray.comp (J.flux p) - c.smulRight (readArray (A.word p)))

/-- Both residuals must be small on the original arrays, including the
scalar times the full spectator. -/
def Matches (p : I) (x y : L) (c : ℂ) : Prop :=
  Tendsto (J.anchor p x - fun _ => c) tailFilter (𝓝 0) ∧
  Tendsto (J.flux p x - (A.insert p y + c • A.word p)) tailFilter (𝓝 0)

theorem read_of_matches {p : I} {x y : L} {c : ℂ} (h : Matches A J p x y c) :
    observe A y p = correct A J x p := by
  have hc : readArray (J.anchor p x) = constants c := germ_eq.mpr h.1
  have hf : readArray (J.flux p x) = readArray (A.insert p y + c • A.word p) :=
    germ_eq.mpr h.2
  change (0, readArray (A.insert p y)) =
    (readArray (J.anchor p x) - constants (scalar (readArray (J.anchor p x))),
     readArray (J.flux p x) - scalar (readArray (J.anchor p x)) • readArray (A.word p))
  rw [hc, scalar_constant, sub_self, hf, map_add, map_smul, add_sub_cancel_right]

/-- The scalar is a function only of the reference array. Re-using the
same reference forces agreement across plateaux and spectator words. -/
theorem matches_of_read {p : I} {x y : L} (h : observe A y p = correct A J x p) :
    Matches A J p x y (scalar (readArray (J.anchor p x))) := by
  let c := scalar (readArray (J.anchor p x))
  change (0, readArray (A.insert p y)) =
    (readArray (J.anchor p x) - constants c,
     readArray (J.flux p x) - c • readArray (A.word p)) at h
  have h₁ : 0 = readArray (J.anchor p x) - constants c := congrArg Prod.fst h
  have h₂ : readArray (A.insert p y) = readArray (J.flux p x) - c • readArray (A.word p) :=
    congrArg Prod.snd h
  refine ⟨germ_eq.mp (sub_eq_zero.mp h₁.symm), germ_eq.mp ?_⟩
  rw [map_add, map_smul]
  exact (eq_sub_iff_add_eq.mp h₂).symm

end WardInterpolation
end
