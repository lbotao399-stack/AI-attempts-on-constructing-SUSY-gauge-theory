import XuGap.MeasureSum
import XuGap.ActualCenteredShellRecover
noncomputable section
open Filter Topology MeasureTheory
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {D : Submodule ℂ H} {S : Superalgebra D} {g : Grading D}
  {P : ℝ→H→L[ℂ] H} {K : ℝ}
  (w : WardCore S g) (p : EnergyCut (S.P 0) P) (R : ℝ) (hk : 0≤K)

include w hk in
theorem actualMeasurement_uniform_fromConstant :
    ∃ C : ℝ, 0≤C ∧ ∀ {E r : ℝ} (he : 0<E) (hr : 0<r), r*E≤1 →
      ∀ (A : Momentum→H→L[ℂ] H) (_h : RegularBand A) (_b : TransferBand (r*E) A),
        MeasurementOrbit g p he hr R K A →
        (∀ (j:ℕ) (u v:H), ExcludesConstant
          (fun x => ⟪u,shellRead centerTest.test (shrinkingTransfer (r*E) j)
              (fun y=>A (x+y)) v⟫_ℂ)) →
        ‖A 0‖≤C*(r*E) := by
  obtain ⟨C,hC⟩ := measurement_rings w p R hk
  let q := (1/4:ℝ)^((1:ℝ)/2)
  refine ⟨|C/(1-q)|,abs_nonneg _,?_⟩
  intro E r he hr hu A h b a hConst
  have he' : 0<r*E := mul_pos hr he
  have hq : 0≤q := by dsimp [q]; positivity
  have hq' : q<1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hh (j : ℕ) (x : Momentum) : ‖shellRead centerTest.test (shrinkingTransfer (r*E) j)
        (fun y=>A (x+y)) - shellRead centerTest.test (shrinkingTransfer (r*E) (j+1))
        (fun y=>A (x+y))‖≤(C*(r*E))*q^j := by
    rw [b.translate h,b.translate h,← map_sub,shrinkingTransfer_succ,b.step,← shrinkingTransfer_ratio he']
    have k := hC he hr hu (shrinkingTransfer_pos he' j) A h b a
    rw [Real.sqrt_eq_rpow] at k
    exact ((b.shift x).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) (b.norm x)).trans k)
  have z := (actualCenteredShell_recover h centerTest.test (shrinkingTransfer_pos he')
    (shrinkingTransfer_limit (r*E)) hConst hq hq' hh).2 0
  rw [show shrinkingTransfer (r*E) 0=r*E by simp [shrinkingTransfer],b.plateau he',pow_zero,mul_one] at z
  refine z.trans ?_
  calc
    C*(r*E)/(1-q) = (C/(1-q))*(r*E) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_abs_self _) he'.le

#print axioms XuGap.actualMeasurement_uniform_fromConstant
end XuGap