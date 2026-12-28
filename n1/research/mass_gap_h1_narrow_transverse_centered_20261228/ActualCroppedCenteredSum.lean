import XuGap.ActualNarrowShellSum
import XuGap.PhysicalBand
noncomputable section
open MeasureTheory Filter Topology
open scoped SchwartzMap InnerProductSpace
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (S:JointSpectrum H) {f:FourMomentum→ℂ} (hf:BoundedSymbol f) (Y:H→L[ℂ] H)
omit [CompleteSpace H] in
include hf in
theorem actualSpectralRead_commMove (x:Momentum):
    Commute (S.read f) (S.move x):=by
  change S.read f*S.read (translationWave (splitPosition x))=
    S.read (translationWave (splitPosition x))*S.read f
  rw [←S.mul hf (translationWave_bounded _),←S.mul (translationWave_bounded _) hf]
  exact congrArg S.read (funext fun _=>mul_comm _ _)

omit [CompleteSpace H] in
include hf in
theorem actualSpectralRead_commBandWave (E:ℝ) (x:Momentum):
    Commute (S.read f) (S.bandWave E x):=
  (actualSpectralRead_commMove S hf x).mul_right (S.cut_comm hf E)

omit [CompleteSpace H] in
include hf in
theorem actualCropped_moving (E r:ℝ) (x:Momentum):
    S.moving (S.read f*Y*S.read f) E r x=S.read f*S.moving Y E r x*S.read f:=by
  rw [S.moving_eq,S.moving_eq]
  have hL:Commute (S.read f) (S.bandWave E (r • x)):=actualSpectralRead_commBandWave S hf E _
  have hR:Commute (S.read f) (S.bandWave E (r • (-x))):=actualSpectralRead_commBandWave S hf E _
  calc
    _ = (S.bandWave E (r • x)*S.read f)*Y*(S.read f*S.bandWave E (r • (-x))):=by noncomm_ring
    _ = _ :=by rw [←hL.eq,hR.eq];noncomm_ring

omit [CompleteSpace H] in
include hf in
theorem actualCropped_shellRead {E:ℝ} (hE:0≤E) (r τ:ℝ) (g:𝓢(Momentum,ℂ)):
    shellRead g τ (S.moving (S.read f*Y*S.read f) E r)=
      S.read f*shellRead g τ (S.moving Y E r)*S.read f:=by
  unfold shellRead
  have hi:Integrable (fun x=>inverseKernel g x • S.moving Y E r (shellShift τ x)):=
    (S.moving_regular Y hE r).integrable (inverseKernel g) τ
  rw [←integral_const_mul_of_integrable hi,
    ←integral_mul_const_of_integrable (hi.const_mul (S.read f))]
  apply integral_congr_ae
  filter_upwards with x
  rw [actualCropped_moving S hf Y E r (shellShift τ x)]
  simp only [mul_smul_comm,smul_mul_assoc]

omit [CompleteSpace H] in
include hf in
theorem actualCropped_centered_tail {E:ℝ} (hE:0≤E) (r e:ℝ)
    (h:Tendsto (fun n:ℕ=>shellRead centerTest.test (shrinkingTransfer e n) (S.moving Y E r))
      atTop (𝓝 0)):
    Tendsto (fun n:ℕ=>shellRead centerTest.test (shrinkingTransfer e n)
      (S.moving (S.read f*Y*S.read f) E r)) atTop (𝓝 0):=by
  simp_rw [actualCropped_shellRead S hf Y hE r]
  simpa using (tendsto_const_nhds.mul h).mul_const (S.read f)

include hf in
theorem actualCropped_centered_bound {E:ℝ} (he:0<E) {δ K:ℝ} (hd:0<δ) (hK:0≤K)
    (h:Tendsto (fun n:ℕ=>shellRead centerTest.test (shrinkingTransfer E n) (S.moving Y E 1))
      atTop (𝓝 0))
    (hShell:∀ n:ℕ,‖shellRead centerRing.test (shrinkingTransfer E n)
      (S.moving (S.read f*Y*S.read f) E 1)‖≤K*actualNarrowShellCost δ (shrinkingTransfer E n)):
    ‖S.moving (S.read f*Y*S.read f) E 1 0‖≤4*K*Real.sqrt δ:=by
  obtain ⟨T⟩:=S.transfers (S.read f*Y*S.read f) he.le (by norm_num:0≤(1:ℝ))
  let A:=S.moving (S.read f*Y*S.read f) E 1
  let B (n:ℕ):=shellRead centerTest.test (shrinkingTransfer E n) A
  have ht:Tendsto B atTop (𝓝 0):=actualCropped_centered_tail S hf Y he.le 1 E h
  have hsum (n:ℕ): ‖B 0-B n‖≤K*∑ j∈Finset.range n,actualNarrowShellCost δ (shrinkingTransfer E j):=by
    induction n with
    | zero=>simp
    | succ n ih=>
      rw [Finset.sum_range_succ,mul_add]
      have hstep:B n-B (n+1)=shellRead centerRing.test (shrinkingTransfer E n) A:=by
        unfold B
        rw [shrinkingTransfer_succ]
        exact T.step _
      have h' :=norm_add_le (B 0-B n) (B n-B (n+1))
      rw [show B 0-B n+(B n-B (n+1))=B 0-B (n+1) by abel,hstep] at h'
      exact h'.trans (add_le_add ih (hShell n))
  have hb:‖B 0‖≤4*K*Real.sqrt δ:=by
    have hlim: Tendsto (fun n=>‖B 0-B n‖) atTop (𝓝 ‖B 0‖):=by simpa using (tendsto_const_nhds.sub ht).norm
    apply le_of_tendsto hlim
    exact Eventually.of_forall fun n=>(hsum n).trans ((mul_le_mul_of_nonneg_left (actualNarrowShellCost_uniform hd he n) hK).trans_eq (by ring_nf))
  have h0:B 0=A 0:=by
    unfold B
    rw [show shrinkingTransfer E 0=E by simp [shrinkingTransfer]]
    simpa only [one_mul] using T.plateau (by simpa using he)
  rwa [h0] at hb

#print axioms XuGap.actualSpectralRead_commMove
#print axioms XuGap.actualSpectralRead_commBandWave
#print axioms XuGap.actualCropped_moving
#print axioms XuGap.actualCropped_shellRead
#print axioms XuGap.actualCropped_centered_tail
#print axioms XuGap.actualCropped_centered_bound
end XuGap
