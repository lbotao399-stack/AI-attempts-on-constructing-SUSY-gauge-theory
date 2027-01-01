import ActualOldNativeDetTailEntryContinuous432
import ActualOldNativeSameWindowResolventPrice432
/-! Actual original ordered determinant tail at fixed positive
stage floor. Preserve every ordered intermediate and root-to-root
distance. A positive inverse-square majorant is integrated
before taking the half coefficient; no signed cancellation. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix MeasureTheory Set Filter Topology
open XuGap.ActualPhysicalWindowResidual851
open scoped BigOperators Matrix
variable {G:Type}[Fintype G][DecidableEq G]
def actualOldNativeDetWordDistance432(d:G→G→ℝ)(i j:G):
    (k:ℕ)→(Fin k→G)→ℝ
  | 0,_=>d i j
  | k+1,w=>d i (w 0)+actualOldNativeDetWordDistance432 d (w 0) j k (fun a=>w a.succ)
theorem actualOldNativeDetOrderedWordAbsPrice432
    (d:G→G→ℝ)(σ b:ℝ)(hb:0≤b)(E:Matrix G G ℝ)
    (hE:∀i j,|E i j|≤b*Real.exp (-σ*d i j))(i j:G)(k:ℕ)(w:Fin k→G):
    |actualWindowOrderedWord432 E i j k w|≤
      b^(k+1)*Real.exp (-σ*actualOldNativeDetWordDistance432 d i j k w):=by
  induction k generalizing i with
  | zero=>simpa [actualWindowOrderedWord432,actualOldNativeDetWordDistance432] using hE i j
  | succ k ih=>
    rw [actualWindowOrderedWord432,actualOldNativeDetWordDistance432,abs_mul]
    calc
      _≤(b*Real.exp (-σ*d i (w 0)))*(b^(k+1)*Real.exp (-σ*actualOldNativeDetWordDistance432 d (w 0) j k (fun a=>w a.succ))):=
        mul_le_mul (hE i (w 0)) (ih (w 0) (fun a=>w a.succ)) (abs_nonneg _) (by positivity)
      _=_:=by
        rw [show -σ*(d i (w 0)+actualOldNativeDetWordDistance432 d (w 0) j k (fun a=>w a.succ))=
          -σ*d i (w 0)+ -σ*actualOldNativeDetWordDistance432 d (w 0) j k (fun a=>w a.succ) by ring,
          Real.exp_add,pow_succ]
        ring
theorem actualOldNativeDetTailWindowWordPointPrice432
    (A:Matrix G G ℝ)(O:NativeWindowRoster G)(u:ℝ)(d:G→G→ℝ)
    (σ a b:ℝ)(ha:0≤a)(hb:0≤b)
    (hR:∀i j,|actualRtilde A O u i j|≤a*Real.exp (-σ*d i j))
    (hE:∀i j,|actualDefect A O u i j|≤b*Real.exp (-σ*d i j))
    (i x:G)(k:ℕ)(w:Fin k→G):
    |actualFirstWindowResolventWord432 A O u i x k w|≤
     a*b^(k+1)*Real.exp (-σ*(d i x+actualOldNativeDetWordDistance432 d x i k w)):=by
  unfold actualFirstWindowResolventWord432
  rw [abs_mul]
  calc
    _≤(a*Real.exp (-σ*d i x))*(b^(k+1)*Real.exp (-σ*actualOldNativeDetWordDistance432 d x i k w)):=
      mul_le_mul (hR i x) (actualOldNativeDetOrderedWordAbsPrice432 d σ b hb _ hE x i k w) (abs_nonneg _) (by positivity)
    _=_:=by
      rw [show -σ*(d i x+actualOldNativeDetWordDistance432 d x i k w)=
        -σ*d i x+-σ*actualOldNativeDetWordDistance432 d x i k w by ring,Real.exp_add]
      ring
theorem actualOldNativeDetTailWindowWordIntegralPrice432
    (A:Matrix G G ℝ)(O:NativeWindowRoster G)(m M0:ℝ)(hm:0<m)(hM:0<M0)
    (hA:(A-m•(1:Matrix G G ℝ)).PosSemidef)(d:G→G→ℝ)
    (σ KR KE:ℝ)(hK:0≤KR)(hE0:0≤KE)
    (hR:∀u:ℝ,0≤u→∀i j,|actualRtilde A O u i j|≤(KR/(M0+u))*Real.exp (-σ*d i j))
    (hE:∀u:ℝ,0≤u→∀i j,|actualDefect A O u i j|≤(KE/(M0+u))*Real.exp (-σ*d i j))
    (i x:G)(k:ℕ)(w:Fin k→G):
    let f:=fun u:ℝ=>actualFirstWindowResolventWord432 A O u i x k w
    IntegrableOn f (Ioi 0) ∧
    |∫u in Ioi (0:ℝ),f u|≤
      (KR*KE/M0)*(KE/M0)^k*Real.exp (-σ*(d i x+actualOldNativeDetWordDistance432 d x i k w)):=by
  dsimp only
  let f:=fun u:ℝ=>actualFirstWindowResolventWord432 A O u i x k w
  let P:=Real.exp (-σ*(d i x+actualOldNativeDetWordDistance432 d x i k w))
  let C:=KR*KE*(KE/M0)^k*P
  have hC:0≤C:=by dsimp [C,P];positivity
  have hpoint:∀u:ℝ,0≤u→|f u|≤C*(1/(M0+u)^2):=by
    intro u hu
    have hp:0<M0+u:=by linarith
    have hb:KE/(M0+u)≤KE/M0:=div_le_div_of_nonneg_left hE0 hM (by linarith)
    have hbk:(KE/(M0+u))^k≤(KE/M0)^k:=pow_le_pow_left₀ (by positivity) hb k
    calc
      _≤(KR/(M0+u))*(KE/(M0+u))^(k+1)*P:=
        actualOldNativeDetTailWindowWordPointPrice432 A O u d σ _ _ (by positivity) (by positivity) (hR u hu) (hE u hu) i x k w
      _=(KR*KE*(KE/(M0+u))^k*P)*(1/(M0+u)^2):=by rw [pow_succ];field_simp [hp.ne'] <;> ring
      _≤_:=by
        dsimp [C]
        gcongr
  obtain ⟨hd,hint⟩:=actualOldNativeShiftedInverseSquareL1432 M0 hM
  have hdC:=hd.const_mul C
  have hfcont:=actualOldNativeDetWindowWordContinuous432 A O m hm hA i x k w
  have hsub:Ioi (0:ℝ)⊆Ici 0:=Ioi_subset_Ici_self
  have hMeas:AEStronglyMeasurable f (volume.restrict (Ioi (0:ℝ))):=(hfcont.mono hsub).aestronglyMeasurable measurableSet_Ioi
  have hf:IntegrableOn f (Ioi 0):=by
    apply hdC.mono' hMeas
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs]
    exact hpoint u (le_of_lt hu)
  refine ⟨hf,?_⟩
  calc
    |∫u in Ioi (0:ℝ),f u|≤∫u in Ioi (0:ℝ),|f u|:=by
      simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm f (μ:=volume.restrict (Ioi (0:ℝ))))
    _≤∫u in Ioi (0:ℝ),C*(1/(M0+u)^2):=by
      apply integral_mono_ae hf.norm hdC
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact hpoint u (le_of_lt hu)
    _=_:=by rw [integral_const_mul,hint];dsimp [C,P];ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetOrderedWordAbsPrice432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetTailWindowWordPointPrice432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetTailWindowWordIntegralPrice432
