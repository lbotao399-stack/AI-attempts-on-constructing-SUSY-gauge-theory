import GapFromTarget.Inputs
import GoT.Lib.Lorentz

/-!
# The representation of the Poincaré group in the frame of the gap theorem

`rep hF` is the representation of a theory of `TargetReconstruction` with index `0` for the time and with space reversed.
-/

noncomputable section
open Complex MeasureTheory Filter Matrix
open Paper (Space lorentzForm)
open TargetReconstruction (Ops Wightman Regular)
open scoped Topology InnerProductSpace SchwartzMap ContDiff ComplexConjugate

namespace GapFromTarget.Dictionary

/-- `GapFromTarget.point` as an isometry. -/
def pt : GoT.E4 ≃ₗᵢ[ℝ] Space where
  toFun := point
  invFun y := WithLp.toLp 2 ![y 3, -y 0, -y 1, -y 2]
  left_inv x := by ext i; fin_cases i <;> simp [point]
  right_inv y := by ext i; fin_cases i <;> simp [point]
  map_add' x y := by ext i; fin_cases i <;> simp [point] <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp [point]
  norm_map' x := by
    simp only [EuclideanSpace.norm_eq, Fin.sum_univ_four]
    congr 1
    simp [point]
    ring

theorem pt_apply (x : GoT.E4) : pt x = point x := rfl

/-- The two descriptions of the Lorentz group agree. -/
theorem point_lorentz (A : GoT.SL2) (x : GoT.E4) :
    point (GoT.lorentz A x) = WithLp.toLp 2 (Paper.lorentz A *ᵥ (point x).ofLp) := by
  have coord (μ : Fin 4) : GoT.lorentz A x μ =
      ∑ ν, x ν * (trace (GoT.pauli μ * A.val * GoT.pauli ν * A.valᴴ)).re / 2 := by
    change (trace (GoT.pauli μ * (A.val * GoT.mink x * A.valᴴ)) / 2).re = _
    simp only [GoT.mink, Fin.sum_univ_four, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul, add_div, add_re, div_ofNat_re, re_ofReal_mul, Matrix.mul_assoc]
  have σ (μ : Fin 4) : GoT.pauli μ = Paper.sigma (index μ) := by
    fin_cases μ <;> rfl
  ext i
  fin_cases i <;>
    simp [point, Matrix.mulVec, dotProduct, Fin.sum_univ_four, coord, σ, index,
      Paper.lorentz, Paper.metric] <;> ring

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {F : TargetReconstruction.Theory V}

/-- The representation in the frame of the gap theorem. -/
def rep (hF : Wightman o F) : GoT.PoincareRep F.H where
  trans x := F.poincare (point x) 1
  trans_add x y v := by
    have h := hF.poincare_mul (point x) (point y) 1 1
    have e : WithLp.toLp 2 (Paper.lorentz 1 *ᵥ (point y).ofLp) = point y := by
      rw [← point_lorentz]
      congr 1
      exact GoT.Lorentz.lorentz_one y
    rw [e, one_mul] at h
    change F.poincare (pt (x + y)) 1 v = _
    rw [map_add]
    exact congrArg (fun U => U v) h
  trans_continuous v := (hF.poincare_continuous v).comp (pt.continuous.prodMk continuous_const)
  lor :=
    { toFun A := F.poincare 0 A
      map_one' := hF.poincare_one
      map_mul' A B := by
        have h := hF.poincare_mul 0 0 A B
        simp only [WithLp.ofLp_zero, mulVec_zero, WithLp.toLp_zero, add_zero] at h
        exact h }
  lor_continuous v := (hF.poincare_continuous v).comp (continuous_const.prodMk continuous_id)
  covariant A x v := by
    have h := hF.poincare_mul 0 (point x) A 1
    have k := hF.poincare_mul (point (GoT.lorentz A x)) 0 1 A
    rw [← point_lorentz, zero_add, mul_one] at h
    simp only [WithLp.ofLp_zero, mulVec_zero, WithLp.toLp_zero, add_zero, one_mul] at k
    exact congrArg (fun U => U v) (h.symm.trans k)

/-- The domain of the fields is the space of smooth vectors. -/
theorem smooth_eq (hF : Wightman o F) (hr : Regular F) : F.domain = (rep hF).smooth := by
  ext ψ
  rw [hr.smooth ψ]
  constructor
  · intro h
    exact h.comp pt.toContinuousLinearEquiv.contDiff
  · intro h
    have h' : ContDiff ℝ ∞ fun x => (rep hF).trans x ψ := h
    have k : ContDiff ℝ ∞ fun a => (rep hF).trans (pt.symm a) ψ := h'.comp pt.symm.toContinuousLinearEquiv.contDiff
    have q : (fun a => F.poincare a 1 ψ) = fun a => (rep hF).trans (pt.symm a) ψ := funext fun a => by
      change F.poincare a 1 ψ = F.poincare (pt (pt.symm a)) 1 ψ
      rw [pt.apply_symm_apply]
    rw [q]
    exact k

/-- The identification of the two spaces. It does not change the vector. -/
def dom (hF : Wightman o F) (hr : Regular F) : F.domain ≃ₗ[ℂ] (rep hF).smooth := LinearEquiv.ofEq _ _ (smooth_eq hF hr)

@[simp] theorem dom_coe (hF : Wightman o F) (hr : Regular F) (ψ : F.domain) : (dom hF hr ψ : F.H) = ψ := rfl

/-- Energy and momentum are those of the target. -/
theorem momentum (hF : Wightman o F) (hr : Regular F) (μ : Fin 4) (ψ : F.domain) :
    ((rep hF).P μ (dom hF hr ψ) : F.H) = F.momentum (index μ) ψ := by
  let u : Space → F.H := fun x => F.poincare x 1 ψ
  have du : Differentiable ℝ u :=
    ((hr.smooth ψ).mp ψ.property).differentiable (by simp)
  let L := pt.toContinuousLinearEquiv.toContinuousLinearMap
  have comp := ((du (L 0)).hasFDerivAt.comp 0 L.hasFDerivAt).fderiv
  have line : deriv (fun t : ℝ => u (t • EuclideanSpace.single (index μ) 1)) 0 =
      fderiv ℝ u 0 (EuclideanSpace.single (index μ) 1) := by
    rw [← (du 0).lineDeriv_eq_fderiv]
    simp only [lineDeriv, zero_add]
  have basis : L (EuclideanSpace.single μ 1) =
      if μ = 0 then EuclideanSpace.single (index μ) 1
      else -EuclideanSpace.single (index μ) 1 := by
    change point _ = _
    ext i
    fin_cases μ <;> fin_cases i <;> simp [point, index]
  change (if μ = 0 then -I else I) • fderiv ℝ (u ∘ L) 0 (EuclideanSpace.single μ 1) =
    -I • deriv (fun t : ℝ => u (t • EuclideanSpace.single (index μ) 1)) 0
  rw [comp, ContinuousLinearMap.comp_apply, map_zero, basis, line]
  split <;> simp

end GapFromTarget.Dictionary
