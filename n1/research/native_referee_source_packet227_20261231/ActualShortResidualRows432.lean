import ActualSelectedCalibration432
import ActualUniformPanelCosts432
import Mathlib.Tactic

/-! The original filled-cell estimate concerns coefficients of the
scalar-subtracted marked exponential, not directly the observed
word minus signed partition sum. For the actual mixed four-slot
calibration roster the residual extraction is exactly one
proper-pair product, with no singleton or odd scalars. -/
namespace ChargeCalibration
open scoped BigOperators
noncomputable section

def pairResidual (x c : ℂ) : ℂ := x-c

def nestedResidual (x x01 x23 c4 c01 c23 : ℂ) : ℂ :=
  x-c4-c01*x23-c23*x01+c01*c23

/-- Exact original marked-exponent coefficient with the only surviving
proper partition. Products of overlapping subsets are zero in the
square-zero source algebra; the disjoint pair product occurs once. -/
theorem nested_residual_identity (x x01 x23 c4 c01 c23 : ℂ) :
    x-(c4+c01*c23)=nestedResidual x x01 x23 c4 c01 c23+
      c01*pairResidual x23 c23+c23*pairResidual x01 c01 := by
  unfold nestedResidual pairResidual
  ring

theorem nested_residual_bound {x x01 x23 c4 c01 c23 : ℂ} {R κ : ℝ}
    (hR : 0 ≤ R) (hκ : 0 ≤ κ)
    (hc01 : ‖c01‖≤R) (hc23 : ‖c23‖≤R)
    (h01 : ‖pairResidual x01 c01‖≤κ) (h23 : ‖pairResidual x23 c23‖≤κ)
    (h4 : ‖nestedResidual x x01 x23 c4 c01 c23‖≤κ) :
    ‖x-(c4+c01*c23)‖ ≤ (1+2*R)*κ := by
  rw [nested_residual_identity]
  calc
    _ ≤ ‖nestedResidual x x01 x23 c4 c01 c23‖+
        ‖c01*pairResidual x23 c23‖+‖c23*pairResidual x01 c01‖ :=
      (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ κ+R*κ+R*κ := by
      simp only [norm_mul]
      exact add_le_add (add_le_add h4 (mul_le_mul hc01 h23 (norm_nonneg _) hR))
        (mul_le_mul hc23 h01 (norm_nonneg _) hR)
    _ = _ := by ring

/-- The proper pair subwords actually required by the original
filled-cell proof are disjoint sublists of the same nested
calibration word, not independent chosen calibration experiments. -/
def pair01 (w : CalibrationWord) : CalibrationWord := w.take 2
def pair23 (w : CalibrationWord) : CalibrationWord := w.drop 2

theorem admitted_pair01 {w : CalibrationWord} (h : admittedWord w) : admittedWord (pair01 w) := by
  obtain ⟨r,j,hw⟩ := h
  exact ⟨r,j,(List.take_sublist 2 w).trans hw⟩

theorem admitted_pair23 {w : CalibrationWord} (h : admittedWord w) : admittedWord (pair23 w) := by
  obtain ⟨r,j,hw⟩ := h
  exact ⟨r,j,(List.drop_sublist 2 w).trans hw⟩

/-- Uniform subpower envelope paid before selection. Original (20)
bounds each coefficient of the restored scalar-subtracted word,
and each proper scalar c has the original P_q^C bound. Spending
q/5 on each source pays the required 4/5 envelope after row scale. -/
theorem nested_subpower_word_bound (L W P R : ℝ) (q : ℕ)
    (hL : 1<L) (hW : 0 ≤ W) (hP : 0 ≤ P) (hR : 0 ≤ R)
    (x x01 x23 c4 c01 c23 : ℂ)
    (hc01 : ‖c01‖ ≤ R*(L^(1/5:ℝ))^q)
    (hc23 : ‖c23‖ ≤ R*(L^(1/5:ℝ))^q)
    (h01 : ‖pairResidual x01 c01‖ ≤ P*(L^(1/5:ℝ))^q*W/decay L q)
    (h23 : ‖pairResidual x23 c23‖ ≤ P*(L^(1/5:ℝ))^q*W/decay L q)
    (h4 : ‖nestedResidual x x01 x23 c4 c01 c23‖ ≤ P*(L^(1/5:ℝ))^q*W/decay L q) :
    ‖x-(c4+c01*c23)‖ ≤ (P*(1+2*R))*(L^(2/5:ℝ))^q*W/decay L q := by
  let Q : ℝ := (L^(1/5:ℝ))^q
  have hQ : 1≤Q := one_le_pow₀ (Real.one_le_rpow hL.le (by norm_num))
  have hd : 0 < decay L q := by unfold decay; positivity
  have h := nested_residual_bound (R:=R*Q) (κ:=P*Q*W/decay L q)
    (by positivity) (by positivity) hc01 hc23 h01 h23 h4
  have hq2 : Q^2=(L^(2/5:ℝ))^q := by
    unfold Q
    rw [← mul_pow,← Real.rpow_add (zero_lt_one.trans hL)]
    congr 1 <;> ring
  calc
    _ ≤ (1+2*(R*Q))*(P*Q*W/decay L q) := h
    _ ≤ ((1+2*R)*Q)*(P*Q*W/decay L q) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith
    _ = _ := by rw [← hq2]; ring

/-- Short compares scalar blocks with the corresponding connected
free amplitudes. The physical four-word normalizer is exactly the
product of the current-pair and bilinear-pair normalizers. -/
theorem nested_row_scale_product (p : Frame) :
    (p.S^2*p.h^2)*(p.h^4)=p.S^2*p.h^6 := by ring

/-- Exact scalar partition-to-free error assembly. Here κ4 is the
connected free amplitude, not the full free four-point function.
Disjoined free Wick and connected expansion use the same pair
partition signs. -/
theorem nested_free_comparison
    (u v : ℝ) (c4 c01 c23 f4 f01 f23 : ℂ) (ε R : ℝ)
    (he : 0 ≤ ε) (hR : 0 ≤ R)
    (hf01 : ‖f01‖ ≤ R) (hf23 : ‖f23‖ ≤ R)
    (h01 : ‖(u:ℂ)*c01-f01‖ ≤ ε) (h23 : ‖(v:ℂ)*c23-f23‖ ≤ ε)
    (h4 : ‖((u*v:ℝ):ℂ)*c4-f4‖ ≤ ε) :
    ‖((u*v:ℝ):ℂ)*(c4+c01*c23)-(f4+f01*f23)‖ ≤ ε+(2*R+ε)*ε := by
  have h23n := (norm_sub_norm_le ((v:ℂ)*c23) f23).trans h23
  have h23b : ‖(v:ℂ)*c23‖ ≤ R+ε := by linarith
  have e : ((u*v:ℝ):ℂ)*(c4+c01*c23)-(f4+f01*f23) =
      (((u*v:ℝ):ℂ)*c4-f4)+(((u:ℂ)*c01-f01)*((v:ℂ)*c23)+
      f01*((v:ℂ)*c23-f23)) := by push_cast; ring
  rw [e]
  calc
    _ ≤ ‖((u*v:ℝ):ℂ)*c4-f4‖+
        (‖((u:ℂ)*c01-f01)*((v:ℂ)*c23)‖+
        ‖f01*((v:ℂ)*c23-f23)‖) :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ ε+ (ε*(R+ε)+R*ε) := by
      simp only [norm_mul]
      exact add_le_add h4 (add_le_add (mul_le_mul h01 h23b (norm_nonneg _) he)
        (mul_le_mul hf01 h23 (norm_nonneg _) hR))
    _ = _ := by ring

end
end ChargeCalibration

#print axioms ChargeCalibration.nested_residual_bound
#print axioms ChargeCalibration.nested_subpower_word_bound
#print axioms ChargeCalibration.nested_free_comparison
