import XuGap.OriginalU06HeatCut851

/-! Compatible original Euclidean heat matrix gives the original
sharp double spectral cut, with polynomial growth uniform in cut
radius. A singleton field's original all-heat matrix is the source. -/
noncomputable section
namespace XuGap.NativeSchwartz
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S:JointSpectrum H)

structure OriginalU06HeatFamily851 where
  matrix:ℝ→H→L[ℂ]H
  degree:ℕ
  C:ℝ
  nonneg:0≤C
  heatBound:∀ t:ℝ,0<t→t≤1→‖matrix t‖≤C*t⁻¹^degree
  compatibility:∀ t s:ℝ,0<t→0≤s→
    matrix (t+s)=S.read (originalWordHeatSymbol851 s)*matrix t*
      S.read (originalWordHeatSymbol851 s)

variable (M:OriginalU06HeatFamily851 S)

def originalU06Height851 (n:ℕ):ℝ := 1/(1+(n:ℝ))
theorem originalU06Height_positive851 (n:ℕ):0<originalU06Height851 n:=by
  unfold originalU06Height851;positivity
theorem originalU06Height_le851 (n:ℕ):originalU06Height851 n≤1:=by
  unfold originalU06Height851
  exact (div_le_iff₀ (by positivity)).2 (by linarith [Nat.cast_nonneg (α:=ℝ) n])
theorem originalU06Height_mul851 (n:ℕ):originalU06Height851 n*(1+(n:ℝ))=1:=by
  unfold originalU06Height851
  field_simp
theorem originalU06Height_antitone851 {n k:ℕ} (h:n≤k):
    originalU06Height851 k≤originalU06Height851 n:=by
  unfold originalU06Height851
  gcongr

def originalU06SharpCut851 (n:ℕ):H→L[ℂ]H :=
  originalU06Inverse851 S (originalU06Height851 n) (1+(n:ℝ))*
    M.matrix (originalU06Height851 n)*
      originalU06Inverse851 S (originalU06Height851 n) (1+(n:ℝ))

theorem originalU06SharpCut_bound851 (n:ℕ):
    ‖originalU06SharpCut851 S M n‖≤
      Real.exp 2*M.C*(1+(n:ℝ))^M.degree:=by
  let t:=originalU06Height851 n
  let e:ℝ:=1+(n:ℝ)
  let A:=originalU06Inverse851 S t e
  have ht:0<t:=originalU06Height_positive851 n
  have he:0≤e:=by unfold e;positivity
  have hh:t*e=1:=originalU06Height_mul851 n
  have htinv:t⁻¹=e:=by
    dsimp [t,e,originalU06Height851]
    simp
  have hA:‖A‖≤Real.exp 1:=by
    simpa [hh] using originalU06Inverse_norm851 S ht.le he
  have hM:=M.heatBound t ht (originalU06Height_le851 n)
  rw [htinv] at hM
  change ‖A*M.matrix t*A‖≤_
  calc
    _≤‖A*M.matrix t‖*‖A‖:=norm_mul_le _ _
    _≤‖A‖*‖M.matrix t‖*‖A‖:=mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _≤Real.exp 1*(M.C*e^M.degree)*Real.exp 1:=
      mul_le_mul (mul_le_mul hA hM (norm_nonneg _) (Real.exp_nonneg _)) hA
        (norm_nonneg _) (by have h:=M.nonneg;positivity)
    _=_:=by rw [show Real.exp 2=Real.exp 1*Real.exp 1 by rw [←Real.exp_add]; norm_num]; ring

theorem originalU06SharpCut_nested851 {n k:ℕ} (hn:n≤k):
    S.cut (1+(n:ℝ))*originalU06SharpCut851 S M k*S.cut (1+(n:ℝ))=
      originalU06SharpCut851 S M n:=by
  let tn:=originalU06Height851 n
  let tk:=originalU06Height851 k
  let en:ℝ:=1+(n:ℝ)
  let ek:ℝ:=1+(k:ℝ)
  have htn:0<tn:=originalU06Height_positive851 n
  have htk:0<tk:=originalU06Height_positive851 k
  have hnk:tk≤tn:=originalU06Height_antitone851 hn
  have hs:0≤tn-tk:=sub_nonneg.mpr hnk
  have hen:0≤en:=by unfold en;positivity
  have hek:0≤ek:=by unfold ek;positivity
  have hek':en≤ek:=by unfold en ek;gcongr
  have hM:=M.compatibility tk (tn-tk) htk hs
  rw [show tk+(tn-tk)=tn by ring] at hM
  change S.cut en*(originalU06Inverse851 S tk ek*M.matrix tk*originalU06Inverse851 S tk ek)*S.cut en=
    originalU06Inverse851 S tn en*M.matrix tn*originalU06Inverse851 S tn en
  rw [←mul_assoc (S.cut en) (originalU06Inverse851 S tk ek*M.matrix tk),←mul_assoc,
    mul_assoc (S.cut en * originalU06Inverse851 S tk ek * M.matrix tk) (originalU06Inverse851 S tk ek)]
  rw [originalU06Inverse_cut851 S htk.le hen hek hek',
      originalU06Inverse_cutComm851 S htk.le hen hek hek',hM]
  have hleft:=originalU06Inverse_heat851 S htn.le hs hen (by linarith :tn-tk≤tn)
  have hright:=originalU06Inverse_heatComm851 S htn.le hs hen (by linarith :tn-tk≤tn)
  rw [show tn-(tn-tk)=tk by ring] at hleft hright
  simp only [←mul_assoc]
  rw [hleft]
  rw [mul_assoc (originalU06Inverse851 S tk en * M.matrix tk)]
  rw [hright]

#print axioms XuGap.NativeSchwartz.originalU06SharpCut_bound851
#print axioms XuGap.NativeSchwartz.originalU06SharpCut_nested851
end XuGap.NativeSchwartz
