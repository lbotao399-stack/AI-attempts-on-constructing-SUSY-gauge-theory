import XuGap.WeakVariation
import XuGap.FourGenerators
import XuGap.GraphHermitian
noncomputable section
open Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (S : JointSpectrum H) (j : Fin 4) (P : Module.End ℂ S.resolution.smooth)
    (hgen : IsTranslationGenerator S j P)
include hgen in
theorem actualGenerator_axis_origin (v : S.resolution.smooth) :
    HasDerivAt (fun t : ℝ => S.move (t • axis j) v)
      (Complex.I • (P v:H)) 0 := hgen.derivative v

include hgen in
theorem actualGenerator_move_slope (v : S.resolution.smooth) (t : ℝ) :
    HasDerivAt (fun s : ℝ => S.move (s • axis j) v)
      (Complex.I • S.move (t • axis j) (P v)) t := by
  have h := ((S.move (t • axis j)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    (actualGenerator_axis_origin S j P hgen v)
  simp only [ContinuousLinearMap.coe_restrictScalars',map_smul] at h
  have h' := HasDerivAt.comp_sub_const t t (by rw [sub_self]; exact h :
    HasDerivAt (fun a : ℝ => S.move (t • axis j) (S.move (a • axis j) v))
      (Complex.I • S.move (t • axis j) (P v)) (t-t))
  refine h'.congr_of_eventuallyEq (Eventually.of_forall fun a => ?_)
  change S.move (a • axis j) v = S.move (t • axis j) (S.move ((a-t) • axis j) v)
  rw [← ContinuousLinearMap.mul_apply,← S.move_add,← add_smul,show t+(a-t) = a by ring]


include hgen in
theorem actualGenerator_back_slope (v : S.resolution.smooth) (r t : ℝ) :
    HasDerivAt (fun s : ℝ => S.move (-((s*r) • axis j)) v)
      ((-↑r * Complex.I) • S.move (-((t*r) • axis j)) (P v)) t := by
  have h := (actualGenerator_move_slope S j P hgen v (-(t*r))).scomp t (((hasDerivAt_id' t).mul_const r).neg)
  simp only [Function.comp_def,one_mul,neg_smul,← Complex.coe_smul,Complex.ofReal_neg,
    smul_smul] at h
  rw [neg_mul,neg_smul]
  exact h

include hgen in
theorem actualGenerator_weak_slope (A : H →L[ℂ] H)
    (u v : S.resolution.smooth) (r t : ℝ) :
    HasDerivAt (fun s : ℝ => ⟪(u:H),S.transport ((s*r) • axis j) A v⟫_ℂ)
      ((↑r * Complex.I) * (⟪(P u : H),S.transport ((t*r) • axis j) A v⟫_ℂ -
        ⟪(u:H),S.transport ((t*r) • axis j) A (P v)⟫_ℂ)) t := by
  have h := (actualGenerator_back_slope S j P hgen u r t).inner ℂ
    ((A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (actualGenerator_back_slope S j P hgen v r t))
  simp only [S.transport_inner]
  simp only [ContinuousLinearMap.coe_restrictScalars',Function.comp_def,map_smul,
    inner_smul_left,inner_smul_right,map_mul,map_neg,Complex.conj_ofReal,Complex.conj_I] at h
  convert h using 1
  ring




include hgen in
theorem actualGenerator_symmetric :
    HermitianCore P := by
  intro u v
  have h := actualGenerator_weak_slope S j P hgen 1 u v 1 0
  simp only [S.transport_unit,ContinuousLinearMap.one_apply,Complex.ofReal_one,one_mul] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp (h.unique (hasDerivAt_const (0:ℝ)
    ⟪(u:H),(v:H)⟫_ℂ))).resolve_left Complex.I_ne_zero)

include hgen in
theorem actualGenerator_weak_diff (A : H →L[ℂ] H)
    (a : Module.End ℂ S.resolution.smooth) (ha : ∀ v : S.resolution.smooth, A v=a v)
    (u v : S.resolution.smooth) :
    HasDerivAt (fun s : ℝ => ⟪(u:H),S.transport (s • axis j) A v⟫_ℂ)
      (Complex.I * ⟪(u:H),(gradedAction P false a v:H)⟫_ℂ) 0 := by
  have h := actualGenerator_weak_slope S j P hgen A u v 1 0
  simp only [mul_one,zero_smul,S.transport_zero,Complex.ofReal_one,one_mul,ha] at h
  change HasDerivAt _ (Complex.I * ⟪(u:H),(gradedAction P false a v:H)⟫_ℂ) _
  rw [gradedAction_even,LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,
    Submodule.coe_sub,inner_sub_right]
  have he := actualGenerator_symmetric S j P hgen u (a v)
  change ⟪(P u:H),(a v:H)⟫_ℂ=⟪(u:H),(P (a v):H)⟫_ℂ at he
  rw [← he]
  exact h

#print axioms XuGap.actualGenerator_axis_origin
#print axioms XuGap.actualGenerator_move_slope
#print axioms XuGap.actualGenerator_back_slope
#print axioms XuGap.actualGenerator_weak_slope
#print axioms XuGap.actualGenerator_symmetric
#print axioms XuGap.actualGenerator_weak_diff
end XuGap
