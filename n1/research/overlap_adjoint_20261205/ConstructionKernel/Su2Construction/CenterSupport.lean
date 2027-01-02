import Su2Construction.CenterAction

/-! Adapt the Wilson-frame estimates of ActualU1AdmittedPolarityU01
to the sign-corrected fundamental face. This does not require a
trivialization of the binary two-form. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

open ActualU1GaugeAdmissionU01 ActualU1WilsonFrameU01 ActualU2APShiftPower
open ActualU1AdjointAlgebraU01 ActualU1BlockShiftU01 ActualU1AdjointChordU01
open ActualU1WilsonGapAlgebraU01 ActualU1MatrixSpectralU01 ActualU1PolarityConvergenceU01

variable {n : ℕ} [NeZero n] (B : Site n → Fin 4 → Fin 4 → ZMod 2)

theorem background_chord (β : ℝ) (U : Config n) (h : backgroundWeight β B U ≠ 0)
    (x : Site n) (μ ν : Fin 4) (hμν : μ < ν) :
    ‖(1:Mat2) - corrected B U x μ ν‖ < (1/120:ℝ) := by
  unfold backgroundWeight at h
  have hx := Finset.prod_ne_zero_iff.mp h x (Finset.mem_univ x)
  have hμ := Finset.prod_ne_zero_iff.mp hx μ (Finset.mem_univ μ)
  have hν := Finset.prod_ne_zero_iff.mp hμ ν (Finset.mem_univ ν)
  simp only [if_pos hμν,plaquetteWeight] at hν
  have hc : collar (corrected B U x μ ν) ≠ 0 := right_ne_zero_of_mul hν
  rw [corrected,← plaquette_group_matrix,← fund_mul] at hc ⊢
  exact collar_chord_lt _ hc

theorem background_adjoint (β : ℝ) (U : Config n) (h : backgroundWeight β B U ≠ 0)
    (x : Site n) (μ ν : Fin 4) (hμν : μ < ν) :
    ‖adMatrix (plaquetteGroup U x μ ν)-1‖ < (1/40:ℝ) := by
  have ha := background_chord B β U h x μ ν hμν
  have hc := adjoint_chord_le (centerElement (B x μ ν) * plaquetteGroup U x μ ν)
  have e (b : ZMod 2) (u : SU2) : adMatrix (centerElement b * u) = adMatrix u := by
    funext i j
    change (adjColor (centerElement b * u) i j : ℂ) = _
    rw [center_adjoint]
    rfl
  rw [e,fund_mul,plaquette_group_matrix,← corrected] at hc
  linarith

theorem closed_chord (β : ℝ) (U : Config n)
    (h : U ∈ closure {V | backgroundWeight β B V ≠ 0})
    (x : Site n) (μ ν : Fin 4) (hμν : μ < ν) :
    ‖(1:Mat2) - corrected B U x μ ν‖ ≤ (1/120:ℝ) := by
  have hc : Continuous (fun V => (1:Mat2) - corrected B V x μ ν) :=
    continuous_const.sub (continuous_const.mul (plaquette_continuous x μ ν))
  exact closure_minimal (fun V hv => (background_chord B β V hv x μ ν hμν).le)
    (isClosed_le hc.norm continuous_const) h

theorem open_switch (β:ℝ) (U:Config n)
    (h:backgroundWeight β B U≠0) (μ ν:Fin 4) (hμν:μ<ν) :
    Switch (shift U μ) (shift U ν) (1/40) := by
  unfold Switch
  simp only [shift_block,blockShift_mul]
  rw [advancePerm_comm ν μ,blockShift_sub]
  apply blockShift_norm_le _ _ _ (by norm_num)
  intro x
  have hc := background_adjoint B β U h x μ ν hμν
  let A := U (x,μ)*U (advance x μ,ν)
  let B := U (x,ν)*U (advance x ν,μ)
  have hp : plaquetteGroup U x μ ν=A*B⁻¹ := by simp [plaquetteGroup,A,B,mul_assoc]
  have hAB : adMatrix A-adMatrix B=(adMatrix (plaquetteGroup U x μ ν)-1)*adMatrix B := by
    rw [hp,adjoint_mul A B⁻¹,adjoint_inverse,sub_mul,one_mul,mul_assoc,adjoint_unitaryL,mul_one]
  have hB := unitary_norm (adMatrix B) (adjoint_unitaryL B)
  have hn : ‖adMatrix A-adMatrix B‖≤1/40 := by
    rw [hAB]
    exact (norm_mul_le _ _).trans (by rw [hB,mul_one]; exact hc.le)
  change ‖shiftFiber U μ x*shiftFiber U ν (advance x μ)-
    shiftFiber U ν x*shiftFiber U μ (advance x ν)‖≤_
  simp only [shiftFiber,seam_other x μ ν hμν.ne,seam_other x ν μ hμν.ne.symm,
    smul_mul_assoc,mul_smul_comm,smul_smul,fiberColor_mul,←adjoint_mul]
  rw [mul_comm (spinSeam x ν) (spinSeam x μ),←smul_sub,←fiberColor_sub]
  change ‖(spinSeam x μ*spinSeam x ν) • fiberColor (adMatrix A-adMatrix B)‖≤_
  rw [norm_smul,norm_mul]
  have hs (ι:Fin 4) : ‖spinSeam x ι‖=1 := by unfold spinSeam; split <;> simp
  rw [hs,hs,one_mul,one_mul]
  exact (fiberColor_norm_le _).trans hn

theorem background_switch (β : ℝ) (U : Config n)
    (h : U ∈ closure {V | backgroundWeight β B V ≠ 0})
    (μ ν : Fin 4) (hμν : μ < ν) : Switch (shift U μ) (shift U ν) (1/40) := by
  have hc : Continuous (fun V : Config n => shift V μ * shift V ν - shift V ν * shift V μ) :=
    ((shift_continuous μ).mul (shift_continuous ν)).sub
      ((shift_continuous ν).mul (shift_continuous μ))
  exact closure_minimal (fun V hv => open_switch B β V hv μ ν hμν)
    (isClosed_le hc.norm continuous_const) h

theorem background_slack (β:ℝ) (U:Config n)
    (h : U ∈ closure {V | backgroundWeight β B V ≠ 0}) : ‖slack (wilsonH U)‖≤1023/1024 := by
  let W := actualWilsonFrame U
  have hE := W.H_square_error (e:=1/40) (fun i j hij=>background_switch B β U h i j hij)
  change ‖W.H^2-1-W.gramSum‖≤30*(1/40:ℝ) at hE
  let E := W.H^2-1-W.gramSum
  have he : W.H^2=1+W.gramSum+E := by dsimp [E]; abel
  have hEn : ‖E‖≤3/4 := by dsimp [E]; linarith
  rw [←actual_H_literal U]
  exact slack_norm_from_gram W.H W.gramSum E W.gramSum_psd W.gramSum_norm hEn he

theorem background_gap (β:ℝ) (U:Config n)
    (h : U ∈ closure {V | backgroundWeight β B V ≠ 0}) (i:Slot n) :
    (1/4:ℝ)≤((actual_wilson_hermitian U).eigenvalues i)^2 :=
  hermitian_gap_from_slack _ _ (background_slack B β U h) i

end XuGap.Su2Construction
end
