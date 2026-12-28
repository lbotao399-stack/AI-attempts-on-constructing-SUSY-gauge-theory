import Admission

/-!
# A signed two-source identity at fixed terminal side

Only the error, the stationary factor and the original undivided
identity are inputs to the source expansion after the matrix data.
The two readings, the determinant sign and its margin are derived.
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 (Config linkMeasure)
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩

variable {S : MagneticScales} {K : ℕ} {V U : Config S.n} {B : ℝ}

def bracket (u v : Fields S.n) (K : ℕ) : ℂ :=
  slotPair (gridProbe S.n 0 K) (gridProbe S.n Real.pi K)
    (asSite u) (asSite (gridJ physicalJ u)) (asSite v) (asSite (gridJ physicalJ v))

structure Expansion (S : MagneticScales) (K : ℕ) (B : ℝ) (U : Config S.n) (b : ℝ) where
  band : Band U B
  size : ℕ
  matrix : Reading band size
  ordered : Ordered matrix
  stationary : ℝ
  exponent : -S.C * (1+S.x) * (S.n:ℝ)^4 ≤ stationary
  coefficient : ∀ u ∈ missing band.F, ∀ v ∈ missing band.F,
    ‖u‖ = 1 → ‖v‖ = 1 → ⟪v,u⟫_ℂ = 0 → ⟪v,gridJ physicalJ u⟫_ℂ = 0 →
    ∃ error : ℂ, ‖error‖ ≤ 1/64 ∧
      b = Real.exp stationary * S.weight * (matrix.D.det * (bracket (S := S) u v K + error)).re

def margin (S : MagneticScales) : ℝ := S.gauge * S.weight * (S.reduced * (1/64))

theorem margin_positive (S : MagneticScales) : 0 < margin S :=
  mul_pos (mul_pos S.gauge_pos S.weight_pos) (mul_pos S.reduced_pos (by norm_num))

theorem expansion_lower {b : ℝ} (t : Terminal S K)
    (q : U ∈ patch (center t) ((S.n:ℝ)⁻¹^4)) (a : Expansion S K t.B U b) : margin S ≤ b := by
  obtain ⟨⟨u,hu,v,hv,nu,nv,pu,pu',z,ht,_,valid⟩,sign,det⟩ :=
    ordered_volume t.s t.timed q S.hc t.small a.matrix a.ordered
  obtain ⟨e,he,eq⟩ := a.coefficient u hu v hv nu nv pu pu'
  have h : bracket (S := S) u v K = (z:ℂ) := ht
  change S.reduced ≤ a.matrix.D.det.re at det
  rw [eq,h,sign,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have price : S.gauge ≤ Real.exp a.stationary := Real.exp_le_exp.mpr a.exponent
  exact mul_le_mul (mul_le_mul_of_nonneg_right price S.weight_pos.le)
    (mul_le_mul det (valid e he) (by norm_num) (S.reduced_pos.le.trans det))
    (mul_nonneg S.reduced_pos.le (by norm_num))
    (mul_nonneg (S.gauge_pos.le.trans price) S.weight_pos.le)

def lower (S : MagneticScales) (V : Config S.n) : ℝ :=
  (linkMeasure S.n).real (patch V ((S.n:ℝ)⁻¹^4)) * margin S / S.upper

theorem lower_positive (S : MagneticScales) (V : Config S.n) : 0 < lower S V :=
  div_pos (mul_pos (patch_positive _ (pow_pos (inv_pos.mpr (Nat.cast_pos.mpr S.hn)) _))
    (margin_positive S)) S.hu

/-- Outside the patch retain the original marginal with its
nonnegative single Pfaffian. The two physical integrals have
one common compensation, even at vanishing vacuum density. -/
structure Saturation (t : Terminal S K)
    (Z pair : ℝ) where
  a : Config S.n → FineSlice
  finite : Integrable (fun U => (a U).coefficient) (linkMeasure S.n)
  control : ∀ U ∈ patch (center t) ((S.n:ℝ)⁻¹^4), good t U →
    Nonempty (Expansion S K t.B U (a U).coefficient)
  u : ℝ
  original : Real.exp (-u) * pair = ∫ U, (a U).coefficient ∂linkMeasure S.n
  vacuum : 0 < Z
  upper : Real.exp (-u) * Z ≤ S.upper

theorem saturation_ratio {Z pair : ℝ} {t : Terminal S K}
    (a : Saturation t Z pair) : lower S (center t) ≤ pair / Z := by
  have r := patch_quotient (center t) (pow_pos (inv_pos.mpr (Nat.cast_pos.mpr S.hn)) 4)
    (margin_positive S) (mul_pos (Real.exp_pos _) a.vacuum) a.upper _
    a.finite (fun U => (a.a U).sign)
    (fun U h => expansion_lower t h (a.control U h (terminal_admission t h)).some)
  rw [← a.original,mul_div_mul_left _ _ (Real.exp_pos _).ne'] at r
  exact r.2

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.margin_positive
#print axioms XuGap.MagneticGrid.expansion_lower
#print axioms XuGap.MagneticGrid.lower_positive
#print axioms XuGap.MagneticGrid.saturation_ratio
