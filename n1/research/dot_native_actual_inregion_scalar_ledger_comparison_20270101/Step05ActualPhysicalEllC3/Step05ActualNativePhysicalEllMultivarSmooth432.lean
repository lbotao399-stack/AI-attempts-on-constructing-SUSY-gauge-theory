import Step05ActualNativePhysicalCovDerivative432
import Step05ActualNativeFineGroupGaugeExact432
import ActualOldUniformEllWeightedCover432

/-! Actual original elliptic physical row is C^3 in the whole
finite real potential, not merely along each ray. Polynomial
derivative price of true signed occurrences is absorbed by the
same original before-L exponential lift mass. The local smooth
series receiver only multiplies by a bump equal one near zero. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators Matrix.Norms.L2Operator
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "V" => RawTopPhysicalPotential432 N.val

theorem rawTopNativePathPolynomialAbsorb432(η D:ℝ)(hη:0<η)(hD:0≤D)(k m:ℕ):
    (((2*m+4:ℕ):ℝ)*D)^k≤
      (2*D/η)^k*(k.factorial:ℝ)*Real.exp (2*η)*Real.exp (η*(m:ℝ)):=by
  let x:=η*((m:ℝ)+2)
  have hx:0≤x:=by unfold x; positivity
  have hfact:(0:ℝ)<k.factorial:=by positivity
  have hp:x^k/(k.factorial:ℝ)≤Real.exp x:=by apply Real.pow_div_factorial_le_exp <;> assumption
  have hp':x^k≤(k.factorial:ℝ)*Real.exp x:=by
    have :=(div_le_iff₀ hfact).mp hp
    linarith [this]
  calc
    _=((2*D/η)*x)^k:=by
      congr 1
      unfold x
      push_cast
      field_simp
      ring
    _=(2*D/η)^k*x^k:=mul_pow _ _ _
    _≤(2*D/η)^k*((k.factorial:ℝ)*Real.exp x):=
      mul_le_mul_of_nonneg_left hp' (by positivity)
    _=_:=by unfold x;rw [show η*((m:ℝ)+2)=2*η+η*(m:ℝ) by ring,Real.exp_add];ring

theorem rawTopNativeActualEllMultivarSmooth432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (x:Site N.val)(p:HistTwo)(a:Fin 3):
    ContDiffAt ℝ 3 (fun A:V=>rawTopNativeGroupEllValue432 N steps row (rawTopPhysicalRealFrame432 A 1) x p a) 0:=by
  obtain ⟨D,hD,hB⟩:=rawTopNativePhysicalDescriptorDerivativeBound432 (n:=N.val)
  let η:=actualOldHistUniformContourWidth432 J κmin row/4
  have hη:0<η:=(actualOldUniformEllWeightedCover432 J steps hA hJ κmin hmin hκ row hRow p p).1
  let C:=fun z:HistTwo×LiftVector=>rawTopOriginalEllCoeff432 steps row z.2 p z.1
  let F:=fun (z:HistTwo×LiftVector)(A:V)=>C z*rawTopNativePhysicalCovLeaf432 x (canonicalRoute z.2)
    (orderedFaceAxis z.1 0) (orderedFaceAxis z.1 1) a A
  let K:=fun k:ℕ=>‖rawTopColorCoeffCLM432 a‖*(2*D/η)^k*(k.factorial:ℝ)*Real.exp (2*η)
  let v:=fun k:ℕ=>fun z:HistTwo×LiftVector=>K k*(Real.exp (η*(actualOrdinaryEllCoverLength432 z.2:ℝ))*|C z|)
  have h0(k:ℕ):0≤K k:=by unfold K;positivity
  have hv0:∀k z,0≤v k z:=by intro k z; exact mul_nonneg (h0 k) (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
  have hv:∀k:ℕ,k≤3→Summable (v k):=by
    intro k _
    have hs(q:HistTwo):Summable (fun z:LiftVector=>Real.exp (η*(actualOrdinaryEllCoverLength432 z:ℝ))*|C (q,z)|):=
      (actualOldUniformEllWeightedCover432 J steps hA hJ κmin hmin hκ row hRow p q).2.1
    have ht:Summable (fun z:HistTwo×LiftVector=>Real.exp (η*(actualOrdinaryEllCoverLength432 z.2:ℝ))*|C z|):=
      (summable_prod_of_nonneg (fun z=>mul_nonneg (Real.exp_pos _).le (abs_nonneg _))).mpr
        ⟨hs,(hasSum_fintype _).summable⟩
    exact ht.mul_left (K k)
  have hleaf(z:HistTwo×LiftVector):=rawTopNativePhysicalCovLeafDerivative432 D hD hB x (canonicalRoute z.2)
    (orderedFaceAxis z.1 0) (orderedFaceAxis z.1 1) a
  have hF:∀z,ContDiff ℝ 3 (F z):=fun z=>ContDiff.const_smul (C z) (hleaf z).1
  have hPrice:∀k:ℕ,k≤3→∀z:HistTwo×LiftVector,∀A:V,A∈Metric.closedBall (0:V) 1→
      ‖iteratedFDeriv ℝ k (F z) A‖≤v k z:=by
    intro k hk z A hA0
    unfold F
    rw [show (fun A'=>C z*rawTopNativePhysicalCovLeaf432 x (canonicalRoute z.2)
      (orderedFaceAxis z.1 0) (orderedFaceAxis z.1 1) a A')=
      C z • rawTopNativePhysicalCovLeaf432 x (canonicalRoute z.2)
      (orderedFaceAxis z.1 0) (orderedFaceAxis z.1 1) a from rfl]
    rw [iteratedFDeriv_const_smul_apply ((hleaf z).1.of_le (by exact_mod_cast hk)).contDiffAt]
    rw [norm_smul,Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((hleaf z).2 k hk A hA0) (abs_nonneg _) |>.trans ?_
    have hp:=rawTopNativePathPolynomialAbsorb432 η D hη (by linarith) k (canonicalRoute z.2).length
    have hm:(canonicalRoute z.2).length=actualOrdinaryEllCoverLength432 z.2:=by rw [canonicalRoute_length];rfl
    rw [hm] at hp ⊢
    unfold v K
    calc
      _≤|C z| *(‖rawTopColorCoeffCLM432 a‖*((2*D/η)^k*(k.factorial:ℝ)*Real.exp (2*η)*Real.exp (η*(actualOrdinaryEllCoverLength432 z.2:ℝ)))):=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (norm_nonneg (rawTopColorCoeffCLM432 a))) (abs_nonneg _)
      _=_:=by ring
  exact rawTopNativeLocalSmoothSeries432 F v hF hv hv0 hPrice

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualEllMultivarSmooth432
