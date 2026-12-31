import OriginalActualPhysicalRowPointwisePrice851

/-! Bind the native compact scalar row prices to the literal actual
(10.9) evaluator and then to one actual typed physical row input. No
independent row energy function. Numerical M,N,ell path estimates,
geometry and aggregate seed/owner ledgers remain their genuine inputs. -/
namespace XuGap.ActualPhysicalRowPriceBinding851
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
 ActualNativeCurvatureChord851 ActualPhysicalRowsBuild851
 ActualPhysicalRowPointwisePrice851 ActualSixPhysicalRows851
open scoped Matrix BigOperators
noncomputable section
variable {F B C K:Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K]
 [DecidableEq F] [DecidableEq C]

omit [Fintype F] [Fintype B] [Fintype K] [DecidableEq F] [DecidableEq C] in
theorem fineRowActual (D:Rows F B C K)(p:F)(U:SU2)(croot:ℝ)
    (hcd:D.cd=croot^2)(hr:D.r p=chord U)
    (hdir:∀ c:Fin 3,D.fine (p,0,c)=croot*curvature U c):
    fineEnergy D p=
      directEnergy (clipped (croot^2) D.bf D.t (chord U)) croot U
        (fun c=>pull D (.inl (p,0,c)))+
      secondaryEnergy (D.mask p) (fun c=>D.fine (p,1,c)) (fun c=>pull D (.inl (p,1,c))) := by
  unfold fineEnergy fineBase directEnergy secondaryEnergy
  simp only [Fin.sum_univ_two,hcd,hr,hdir]
  ring

omit [Fintype F] [Fintype B] [Fintype K] [DecidableEq F] [DecidableEq C] in
theorem noiseRowActual (D:Rows F B C K)(b:B)(U:SU2)(croot:ℝ)
    (hκ:D.κ=croot^2)(hn:D.n b=chord U)
    (hdir:∀ c:Fin 3,D.noise (b,c)=croot*curvature U c):
    noiseEnergy D b=directEnergy (croot^2*chord U^2/2) croot U
      (fun c=>pull D (.inr (b,c))) := by
  unfold noiseEnergy noiseBase directEnergy
  simp only [hκ,hn,hdir]

theorem secondaryCancel (m:Bool)(e:Fin 3→ℝ):
    (∑ c,(if m then e c else 0)*e c)-
      (∑ c,(if m then e c else 0)^2)/2-
      (if m then (∑ c,(e c)^2)/2 else 0)=0:=by
  cases m
  · simp
  · simp [pow_two]; ring

omit [Fintype F] [Fintype B] [Fintype C] [Fintype K] [DecidableEq F] [DecidableEq C] in
theorem coarseRowActual (D:Rows F B C K)(q:C)(U:SU2)(croot:ℝ)
    (hcd:D.cdc=croot^2)(hr:D.rc q=chord U)
    (hdir:∀ c:Fin 3,D.coarse (q,0,c)=croot*curvature U c):
    coarseEnergy D q=actualCoarseDirect U croot D.bc D.tc:=by
  let a:=clamp D.tc (chord U)
  have h0:(∑ c:Fin 3,(a*(croot*curvature U c))*(croot*curvature U c))=
      croot^2*a*(∑ c:Fin 3,(curvature U c)^2):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _; ring
  have h1:(∑ c:Fin 3,(a*(croot*curvature U c))^2)=
      croot^2*a^2*(∑ c:Fin 3,(curvature U c)^2):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _; ring
  have hs:=secondaryCancel (D.maskc q) (fun c=>D.coarse (q,1,c))
  unfold coarseEnergy coarseBase actualCoarseDirect
  simp only [Fin.sum_univ_two,carry,coarseCarry,show (1:Fin 2)≠0 by decide,if_false,hcd,hr,hdir]
  change (∑ c:Fin 3,a*(croot*curvature U c)*(croot*curvature U c))+
    (∑ c:Fin 3,(if D.maskc q then D.coarse (q,1,c) else 0)*D.coarse (q,1,c))-
    ((∑ c:Fin 3,(a*(croot*curvature U c))^2)+
      (∑ c:Fin 3,(if D.maskc q then D.coarse (q,1,c) else 0)^2))/2-
    (clipped (croot^2) D.bc D.tc (chord U)+(if D.maskc q then (∑ c:Fin 3,(D.coarse (q,1,c))^2)/2 else 0))=
    croot^2*(a-a^2/2)*(∑ c:Fin 3,(curvature U c)^2)-clipped (croot^2) D.bc D.tc (chord U)
  rw [h0,h1]
  ring_nf at hs ⊢
  linarith only [hs]

variable {n m:ℕ} [NeZero n] [NeZero m]

/-- Native physical record on the actual fine/coarse geometries.
Truncated transported kernel rows retain their true indices. -/
structure Input where
  U:Config n
  V:Config m
  fx:F→Site n
  fμ:F→Fin 4
  fν:F→Fin 4
  cx:C→Site m
  cμ:C→Fin 4
  cν:C→Fin 4
  bond:B→Link m
  Q:B→SU2
  cd:ℝ
  bf:ℝ
  t:ℝ
  κ:ℝ
  cdc:ℝ
  bc:ℝ
  tc:ℝ
  rsel:ℝ
  df:F→F→ℝ
  dc:C→C→ℝ
  ell:Matrix (F×Fin 3) (F×Fin 3) ℝ
  ellc:Matrix (C×Fin 3) (C×Fin 3) ℝ
  M:Matrix (InputRow F B) (CC C) ℝ
  N:Matrix K (CC C) ℝ

def Input.eval (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K)):Rows F B C K :=
  physicalRows X.U X.V X.fx X.fμ X.fν X.cx X.cμ X.cν X.bond X.Q
    X.cd X.bf X.t X.κ X.cdc X.bc X.tc X.rsel X.df X.dc X.ell X.ellc X.M X.N

def Input.fineGroup (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))(p:F):SU2:=
  plaquetteGroup X.U (X.fx p) (X.fμ p) (X.fν p)
def Input.noiseGroup (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))(b:B):SU2:=
  X.V (X.bond b)*(X.Q b)⁻¹
def Input.coarseGroup (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))(q:C):SU2:=
  plaquetteGroup X.V (X.cx q) (X.cμ q) (X.cν q)

variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

omit [Fintype B] [Fintype K] [DecidableEq F] [DecidableEq C] in
/-- Direct fine pointwise scalar EXACT from native physical input;
same transported second component and same pull. -/
theorem evalFineRow (p:F)(hcd:0≤X.cd):
    fineEnergy X.eval p=
      directEnergy (clipped ((Real.sqrt X.cd)^2) X.bf X.t (chord (X.fineGroup p)))
        (Real.sqrt X.cd) (X.fineGroup p) (fun c=>pull X.eval (.inl (p,0,c)))+
      secondaryEnergy (X.eval.mask p) (fun c=>X.eval.fine (p,1,c)) (fun c=>pull X.eval (.inl (p,1,c))) :=by
  apply fineRowActual X.eval p (X.fineGroup p) (Real.sqrt X.cd)
  · change X.cd=(Real.sqrt X.cd)^2
    exact (Real.sq_sqrt hcd).symm
  · rfl
  · intro c
    simp [Input.eval,physicalRows,faceK,Input.fineGroup]

omit [Fintype B] [Fintype K] [DecidableEq F] [DecidableEq C] in
theorem evalNoiseRow (b:B)(hκ:0≤X.κ):
    noiseEnergy X.eval b=directEnergy ((Real.sqrt X.κ)^2*chord (X.noiseGroup b)^2/2)
      (Real.sqrt X.κ) (X.noiseGroup b) (fun c=>pull X.eval (.inr (b,c))) :=by
  apply noiseRowActual X.eval b (X.noiseGroup b) (Real.sqrt X.κ)
  · change X.κ=(Real.sqrt X.κ)^2
    exact (Real.sq_sqrt hκ).symm
  · rfl
  · intro c
    rfl

omit [Fintype B] [Fintype K] [DecidableEq F] [DecidableEq C] in
theorem evalCoarseRow (q:C)(hcd:0≤X.cdc):
    coarseEnergy X.eval q=actualCoarseDirect (X.coarseGroup q) (Real.sqrt X.cdc) X.bc X.tc:=by
  apply coarseRowActual X.eval q (X.coarseGroup q) (Real.sqrt X.cdc)
  · change X.cdc=(Real.sqrt X.cdc)^2
    exact (Real.sq_sqrt hcd).symm
  · rfl
  · intro c
    simp [Input.eval,physicalRows,faceK,Input.coarseGroup]

end
end XuGap.ActualPhysicalRowPriceBinding851
#print axioms XuGap.ActualPhysicalRowPriceBinding851.fineRowActual
#print axioms XuGap.ActualPhysicalRowPriceBinding851.noiseRowActual
#print axioms XuGap.ActualPhysicalRowPriceBinding851.coarseRowActual
#print axioms XuGap.ActualPhysicalRowPriceBinding851.evalFineRow
#print axioms XuGap.ActualPhysicalRowPriceBinding851.evalNoiseRow
#print axioms XuGap.ActualPhysicalRowPriceBinding851.evalCoarseRow
