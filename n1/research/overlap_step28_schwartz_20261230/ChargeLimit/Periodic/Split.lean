import ChargeLimit.Periodic.Determinants

/-! Recover the two directional blocks of the complex derivative from real partial derivatives. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.WindowBound

open Matrix
open FiniteDet (momentum slot)
open Screening (mesh mesh_pos)
open Infrared (z)
variable {N : ℕ+} {h m n K : ℝ} {u v w : Space} {x y : Lattice N}
  {i j a b : Fin 4} {c : Root} {s : Bool} {t : ℂ}
open RealWave (Pair)
open FiniteDet (flat move translate)
open scoped ComplexConjugate

open RealWave (e₁ e₂ travel)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : Pair → E} {C D : E}

lemma splitting (hf : DifferentiableAt ℂ F 0)
    (h₁ : HasDerivAt (fun x : ℝ => F (x,(0:ℝ))) C 0)
    (h₂ : HasDerivAt (fun y : ℝ => F ((0:ℝ),y)) D 0) (v : Pair) :
    deriv (fun t : ℂ => F (t • v)) 0 = v.1 • C + v.2 • D := by
  have he (w : Pair) : HasDerivAt (fun x : ℝ => F (x • w)) (fderiv ℂ F 0 w) 0 := by
    have hd : HasFDerivAt F (fderiv ℂ F 0) ((0:ℝ) • w) := by
      rw [zero_smul]
      exact hf.hasFDerivAt
    exact (hd.restrictScalars ℝ).comp_hasDerivAt 0 (travel w 0)
  have ha : fderiv ℂ F 0 e₁ = C := by
    apply HasDerivAt.unique (he e₁)
    simpa only [e₁,Prod.smul_mk,Complex.real_smul,mul_one,mul_zero,Complex.ofReal_zero] using h₁
  have hb : fderiv ℂ F 0 e₂ = D := by
    apply HasDerivAt.unique (he e₂)
    simpa only [e₂,Prod.smul_mk,Complex.real_smul,mul_one,mul_zero,Complex.ofReal_zero] using h₂
  have hd : HasFDerivAt F (fderiv ℂ F 0) ((0:ℂ) • v) := by
    rw [zero_smul]
    exact hf.hasFDerivAt
  have hr : HasDerivAt (fun t : ℂ => t • v) v 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℂ)).smul_const v
  refine (hd.comp_hasDerivAt 0 hr).deriv.trans ?_
  change fderiv ℂ F 0 v = _
  have hv : v = v.1 • e₁ + v.2 • e₂ := by simp [e₁,e₂]
  conv_lhs => rw [hv]
  rw [map_add,map_smul,map_smul,ha,hb]

end ChargeLimit.VectorLoop.WindowBound
