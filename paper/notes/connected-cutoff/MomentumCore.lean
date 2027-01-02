import ChargeWords
import ChargeVacuum
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! A translation-invariant, norm-dense subspace of the Wightman domain
approximates the joint graph of the four translation generators. -/
namespace Paper.IsWightman
open Filter Matrix
open scoped Topology InnerProductSpace SchwartzMap
noncomputable section
variable {T : QuantumTheory}

set_option maxHeartbeats 1500000 in
theorem lorentz_identity : lorentz 1 = 1 := by
  have h₀ : sigma 0 = !![0,1;1,0] := rfl
  have h₁ : sigma 1 = !![0,-Complex.I;Complex.I,0] := rfl
  have h₂ : sigma ⟨2,by decide⟩ = !![1,0;0,-1] := rfl
  have h₃ : sigma ⟨3,by decide⟩ = 1 := rfl
  have g₀ : metric 0 = -1 := by simp [metric, show (0:Fin 4) ≠ 3 by decide]
  have g₁ : metric 1 = -1 := by simp [metric, show (1:Fin 4) ≠ 3 by decide]
  have g₂ : metric ⟨2,by decide⟩ = -1 := if_neg (by decide)
  have g₃ : metric ⟨3,by decide⟩ = 1 := if_pos (by decide)
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    norm_num [lorentz,g₀,g₁,g₂,g₃,h₀,h₁,h₂,h₃,Matrix.one_apply,Matrix.trace_fin_two,
      Matrix.mul_apply,Fin.sum_univ_two,Complex.I_mul_I]

variable (hw : IsWightman T)
include hw

theorem translation_add (a b : Space) (x : T.H) :
    T.poincare (a+b) 1 x = T.poincare a 1 (T.poincare b 1 x) := by
  have he := hw.poincare_mul a b 1 1
  simp only [lorentz_identity,one_mulVec,WithLp.toLp_ofLp,one_mul] at he
  rw [he]
  rfl

def translate (a : Space) : T.domain →ₗ[ℂ] T.domain where
  toFun x := ⟨T.poincare a 1 x, hw.poincare_domain a 1 x x.property⟩
  map_add' _ _ := Subtype.ext (map_add (T.poincare a 1) _ _)
  map_smul' c _ := Subtype.ext (map_smul (T.poincare a 1) c _)

@[simp] theorem translate_zero (x : T.domain) : hw.translate 0 x = x :=
  Subtype.ext (show T.poincare 0 1 x = (x:T.H) by rw [hw.poincare_one]; rfl)

theorem translate_momentum (a : Space) (μ : Fin 4) (x : T.domain) :
    hw.momentumMap μ (hw.translate a x) = T.poincare a 1 (hw.momentumMap μ x) := by
  let L := (T.poincare a 1).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have hd := L.hasFDerivAt.comp_hasDerivAt 0 (hw.momentum_domain μ x x.property).hasDerivAt
  have he (t : ℝ) : T.poincare (t • EuclideanSpace.single μ 1) 1 (hw.translate a x) =
      L (T.poincare (t • EuclideanSpace.single μ 1) 1 x) := by
    change T.poincare _ 1 (T.poincare _ 1 x) = T.poincare _ 1 (T.poincare _ 1 x)
    rw [← hw.translation_add,← hw.translation_add,add_comm]
  change T.momentum μ (hw.translate a x) = T.poincare a 1 (T.momentum μ x)
  unfold QuantumTheory.momentum
  rw [map_smul,funext he]
  exact congrArg (fun z : T.H => -Complex.I • z) hd.deriv

theorem trajectory_deriv (μ : Fin 4) (x : T.domain) (t : ℝ) :
    HasDerivAt (fun r : ℝ => -Complex.I • T.poincare (r • EuclideanSpace.single μ 1) 1 x)
      (hw.momentumMap μ (hw.translate (t • EuclideanSpace.single μ 1) x)) t := by
  let y := hw.translate (t • EuclideanSpace.single μ 1) x
  have h0 : HasDerivAt (fun r : ℝ => -Complex.I •
      T.poincare (r • EuclideanSpace.single μ 1) 1 y) (hw.momentumMap μ y) (t-t) := by
    rw [sub_self]
    exact (hw.momentum_domain μ y y.property).hasDerivAt.const_smul (-Complex.I)
  refine (h0.comp_sub_const t t).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  change -Complex.I • T.poincare _ 1 x =
      -Complex.I • T.poincare _ 1 (T.poincare (t • EuclideanSpace.single μ 1) 1 x)
  rw [← hw.translation_add,← add_smul,sub_add_cancel]

def partialGraph (s : Finset (Fin 4)) : T.domain →ₗ[ℂ] T.H × (Fin 4 → T.H) where
  toFun x := ((x:T.H),fun μ => if μ ∈ s then hw.momentumMap μ x else 0)
  map_add' x y := by
    refine Prod.ext rfl (funext fun μ => ?_)
    by_cases h : μ ∈ s <;> simp [h]
  map_smul' c x := by
    refine Prod.ext rfl (funext fun μ => ?_)
    by_cases h : μ ∈ s <;> simp [h]

theorem graph_dist (s : Finset (Fin 4)) (a : Space) (x y : T.domain) :
    dist (hw.partialGraph s (hw.translate a x)) (hw.partialGraph s (hw.translate a y)) =
      dist (hw.partialGraph s x) (hw.partialGraph s y) := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub,← map_sub,← map_sub]
  simp only [Prod.norm_def,Pi.norm_def,partialGraph,LinearMap.coe_mk,AddHom.coe_mk,
    hw.translate_momentum]
  have he (μ : Fin 4) : ‖if μ ∈ s then T.poincare a 1 (hw.momentumMap μ (x-y)) else 0‖₊ =
      ‖if μ ∈ s then hw.momentumMap μ (x-y) else 0‖₊ := by
    by_cases h : μ ∈ s <;> simp only [h,if_true,if_false,LinearIsometryEquiv.nnnorm_map]
  simp only [he]
  rw [show ‖(hw.translate a (x-y):T.H)‖ = ‖((x-y:T.domain):T.H)‖ from
    (T.poincare a 1).norm_map _]

end
end Paper.IsWightman
