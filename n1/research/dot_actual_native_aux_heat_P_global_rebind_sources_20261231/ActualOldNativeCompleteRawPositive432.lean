import ActualOldNativeCompleteRepairAuxPositive432
import ActualOldEffectiveComplexBondRoster432

/-! Absolute bound in the exact original whole-tag raw and
repair law. Actual real raw density and original physical tag
weights need their true sign receipts; unit normalization is
not a sufficient substitute. Native source candidate. -/
namespace XuGap.ActualStationaryCompleteRawRead944
open MeasureTheory
open scoped BigOperators
open XuGap
open XuGap.ActualFiniteSU2OverlapU01 (SU2 gaugeHaar)
open XuGap.ActualStationaryCompleteRepairSigned944
open XuGap.ActualStationaryCompleteRepairRead944
open XuGap.ActualRepairInstructionJoint948
open XuGap.ActualRepairInstructionCycleWeight948
noncomputable section
variable {n m:ℕ} {A B T:Type} [Fintype A] [Fintype B] [Fintype T]
variable {K:Type*}[Fintype K] {S O:Type*} {y:ℝ}
variable {C Aux G X:Type*}[Fintype C][DecidableEq C]
  [Fintype Aux][DecidableEq Aux][Fintype G][Fintype X]

/-- Genuine complete raw probability norm contraction at one
held state, with actual original tag and raw density positivity of the actual normalized density proved from the
original single bond donor, and actual tag positivity explicit. Caller must populate these with the true reference,
not use positivity of arbitrary unit signed callbacks. -/
theorem actualCompleteRawNormBound432
    (D:CompleteRawStep (n:=n) (m:=m) (A:=A) (B:=B) (T:=T) (K:=K) S O y)
    (hy:0≤y)(x:S)(F:O→ℂ)(hF:D.Adm F)(hUnit:D.Adm (fun _=>1))
    (hW:∀R,0≤originalWholeWeight944 (D.s x) (D.b x) (D.t x) (D.U x) R)
    (M:ℝ)(hM:0≤M)(hBound:∀R V,‖F (D.out x R V)‖≤M):
    ‖D.read F x‖≤M:=by
  classical
  have hDensity:∀(R:OriginalWholeTag944 m A B T)(V:K→SU2),
      0≤originalRawRosterDensity944 y (D.Q x R) V:=by
    intro R V
    unfold originalRawRosterDensity944
    exact Finset.prod_nonneg fun k _=>
      (originalNativeBondDensityPositive944 y hy (D.Q x R k) (V k)).le
  have hI:∀R:OriginalWholeTag944 m A B T,
      Integrable (fun V:K→SU2=>originalRawRosterDensity944 y (D.Q x R) V)
        (Measure.pi fun _ :K=>gaugeHaar):=by
    intro R
    have h:Integrable (fun V:K→SU2=>
        (originalRawRosterDensity944 y (D.Q x R) V:ℂ))
        (Measure.pi fun _ :K=>gaugeHaar):=by
      simpa only [one_mul] using D.integral x (fun _=>1) hUnit R
    have heq : (fun V:K→SU2=>
        ‖(originalRawRosterDensity944 y (D.Q x R) V:ℂ)‖)=
          (fun V:K→SU2=>originalRawRosterDensity944 y (D.Q x R) V):=by
      funext V
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hDensity R V)]
    rw [←heq]
    exact h.norm
  have hR:∀R:OriginalWholeTag944 m A B T,
      ‖∫ V:K→SU2,F (D.out x R V)*
          (originalRawRosterDensity944 y (D.Q x R) V:ℂ)
          ∂(Measure.pi fun _ :K=>gaugeHaar)‖≤M:=by
    intro R
    calc
      _≤∫ V:K→SU2,‖F (D.out x R V)*
          (originalRawRosterDensity944 y (D.Q x R) V:ℂ)‖
          ∂(Measure.pi fun _ :K=>gaugeHaar):=norm_integral_le_integral_norm _
      _≤∫ V:K→SU2,M*originalRawRosterDensity944 y (D.Q x R) V
          ∂(Measure.pi fun _ :K=>gaugeHaar):=by
        apply integral_mono_ae (D.integral x F hF R).norm ((hI R).const_mul M)
        apply Filter.Eventually.of_forall
        intro V
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hDensity R V)]
        exact mul_le_mul_of_nonneg_right (hBound R V) (hDensity R V)
      _=M:=by rw [integral_const_mul,originalRawRosterUnit944 y hy,mul_one]
  have hWS:(∑R:OriginalWholeTag944 m A B T,
      originalWholeWeight944 (D.s x) (D.b x) (D.t x) (D.U x) R)=1:=
    originalWholeWeightUnit944 (n:=n) (m:=m)
      (fun _=>D.s x (D.U x)) (fun _=>D.b x (D.U x))
      (fun _=>D.t x (D.U x))
      (fun _ j=>D.hs x j) (fun _ i e=>D.hb x i e)
      (fun _ i j=>D.ht x i j) (D.U x)
  unfold CompleteRawStep.read
  calc
    _≤∑R:OriginalWholeTag944 m A B T,
      ‖(∫ V:K→SU2,F (D.out x R V)*
          (originalRawRosterDensity944 y (D.Q x R) V:ℂ)
          ∂(Measure.pi fun _ :K=>gaugeHaar))*
        (originalWholeWeight944 (D.s x) (D.b x) (D.t x) (D.U x) R:ℂ)‖:=
      norm_sum_le _ _
    _≤∑R:OriginalWholeTag944 m A B T,
      M*originalWholeWeight944 (D.s x) (D.b x) (D.t x) (D.U x) R:=by
      apply Finset.sum_le_sum
      intro R _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hW R)]
      exact mul_le_mul_of_nonneg_right (hR R) (hW R)
    _=M:=by rw [←Finset.mul_sum,hWS,mul_one]

/-- One actual complete reference read, same raw/repair
sample, no independent observer law. The auxiliary
probability positivity is proved in the imported source. -/
theorem actualCompleteRepairNormBound432 [Nonempty G]
    (D:CompleteRawStep (n:=n) (m:=m) (A:=A) (B:=B) (T:=T) (K:=K) S O y)
    (hy:0≤y)(x:S)(len:C→ℕ)(hl:∀c,cycleTotal (len c)≠0)
    (F:O→AuxObserver (Aux:=Aux) (G:=G) (X:=X) len)
    (hF:∀o,AuxIntegrable len (F o))
    (hRead:D.Adm (fun o=>repairAuxRead len (F o)))
    (hUnit:D.Adm (fun _=>1))
    (hW:∀R,0≤originalWholeWeight944 (D.s x) (D.b x) (D.t x) (D.U x) R)
    (M:ℝ)(hM:0≤M)(hB:∀o c m g p,‖F o c m g p‖≤M):
    ‖completeRepairRead D len F x‖≤M:=by
  unfold completeRepairRead
  apply actualCompleteRawNormBound432 D hy x _ hRead hUnit hW M hM
  intro R V
  exact actualRepairAuxNormBound432 len hl _ (hF (D.out x R V)) M hM (hB _)

end
end XuGap.ActualStationaryCompleteRawRead944