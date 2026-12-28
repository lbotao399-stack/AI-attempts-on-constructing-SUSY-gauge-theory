import XuGap.OddBand
import XuGap.TwistedJacobi
import XuGap.BallWaves
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D : Submodule ℂ H} (Q : Module.End ℂ D) (B : Spatial→Module.End ℂ D)
variable (c : ℂ) (p : H→ₗ[ℂ] D) {R K : ℝ}

omit [CompleteSpace H] in
theorem actualUncutOdd_inner (hq : Q.IsSymmetric) (hB : ∀ x, (B x).IsSymmetric)
    (hLocal : ∀ x y, R < ‖y-x‖ → Commute (oddDiff Q (B x)) (B y) ∧
      Commute (oddDiff (Q*Q) (B x)) (B y))
    (x y : Spatial) (hxy : R < ‖y-x‖) (v : D) :
    ⟪(c • oddDiff Q (B x) v:D),(c • oddDiff Q (B y) v:D)⟫_ℂ+
     ⟪(c • oddDiff Q (B y) v:D),(c • oddDiff Q (B x) v:D)⟫_ℂ=0 := by
  obtain ⟨h1,h2⟩ := hLocal x y hxy
  have hp := LinearMap.congr_fun (locality_jacobi h1 h2) v
  rw [LinearMap.add_apply,Module.End.mul_apply,Module.End.mul_apply,LinearMap.zero_apply] at hp
  rw [inner_smul_left,inner_smul_left,inner_smul_right,inner_smul_right,
    oddDiff_skew hq (hB x),oddDiff_skew hq (hB y),← mul_add,← mul_add,← inner_add_right,← neg_add,hp,
    neg_zero,inner_zero_right,mul_zero,mul_zero]

def actualUncutOddColumn (x : Spatial) (_hK : 0≤K)
    (hBound : ∀ x (v:H), ‖(c • oddDiff Q (B x) (p v):D)‖≤K*‖v‖) : H→L[ℂ] H :=
  ((c:ℂ) • (D.subtype.comp ((oddDiff Q (B x)).comp p))).mkContinuous K (by
    intro v
    exact hBound x v)

def actualUncutOddBand (hK : 0≤K) (hq : Q.IsSymmetric) (hB : ∀ x, (B x).IsSymmetric)
    (hLocal : ∀ x y, R<‖y-x‖ → Commute (oddDiff Q (B x)) (B y) ∧
      Commute (oddDiff (Q*Q) (B x)) (B y))
    (hBound : ∀ x (v:H), ‖(c • oddDiff Q (B x) (p v):D)‖≤K*‖v‖)
    (hCont : ∀ v:H, Continuous (fun x => ((c • oddDiff Q (B x) (p v):D):H))) :
    OddBand H R K K where
  A x := actualUncutOddColumn Q B c p x hK hBound
  B x := actualUncutOddColumn Q B c p x hK hBound
  contA := hCont
  contB := hCont
  boundA x := ContinuousLinearMap.opNorm_le_bound _ hK (hBound x)
  boundB x := ContinuousLinearMap.opNorm_le_bound _ hK (hBound x)
  locality x y h v := actualUncutOdd_inner Q B c hq hB hLocal x y h (p v)

theorem actualProjectedOdd_box {M N : ℝ} (a : OddBand H R M N)
    (P : H→L[ℂ] H) (hp : ‖P‖≤1) (hcont : Continuous (fun y=>P*a.A y))
    {b : Fin 3→ℝ} (hb : ∀ i, 0<b i) :
    ‖∫ y, boxKernel spatialKernel b 0 y • (P*a.A y)‖≤
      oddConstant R M N spatialKernel * √(b 0*b 1*b 2) := by
  have h := boxKernel_integrable spatialKernel hb 0
  have hbound (y:Spatial) : ‖P*a.A y‖≤M :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hp).trans (a.boundA _))
  have hi := spatial_smear_integrable h.1 hcont hbound
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
  intro v
  have hv := spatial_smear_integrable h.1 (a.contA v) (M:=M*‖v‖)
    (fun y => (a.A y).le_of_opNorm_le (a.boundA y) v)
  have hbox := a.box spatialKernel hb 0 v
  have eq : (∫ y, boxKernel spatialKernel b 0 y • (P*a.A y)) v =
      P (∫ y, boxKernel spatialKernel b 0 y • a.A y v) := by
    rw [ContinuousLinearMap.integral_apply hi,← P.integral_comp_comm hv]
    apply integral_congr_ae
    filter_upwards with y
    rw [map_smul]
    rfl
  rw [eq]
  exact ((P.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hp)).trans hbox

#print axioms XuGap.actualUncutOdd_inner
#print axioms XuGap.actualUncutOddColumn
#print axioms XuGap.actualUncutOddBand
#print axioms XuGap.actualProjectedOdd_box
end XuGap