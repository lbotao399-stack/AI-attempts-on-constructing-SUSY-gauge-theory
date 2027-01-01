import ActualOldNativePhysicalContourJetCover432
/-! The genuine canonical same-level and mixed old physical contour
coefficient jet envelopes, with original Fourier coefficient, signed
route, actual mixed displacement and hit retained. No generic numerical
matrix chosen in place of the actual old row. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualGeneratedSeedGeometry851
open scoped Matrix BigOperators ContDiff
variable {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E]
local instance (p:Prop):Decidable p:=Classical.propDecidable p

set_option maxHeartbeats 1200000 in
theorem actualOldNativeSameContourJetEntry432{n:ℕ}[NeZero n]{A B:Type}
    (T:FlatSymbol A B)(U:E→Config n)(s:E)(R k:ℕ)(x y:Site n)(a:A)(b:B)(ca cb:Fin 3)
    (H J:LiftVector→ℝ)(hH:Summable (fun z=>H z*J z))
    (h0:∀z,0≤H z)(hJ:∀z,0≤J z)
    (hc:∀z,|actualPhysicalFourierCoefficient T z a b|≤H z)
    (hpath:∀z,ContDiffAt ℝ k (fun v=>gaugeTransportEntry (U v) x (canonicalRoute z) ca cb) s)
    (hjet:∀z,‖iteratedFDeriv ℝ k (fun v=>gaugeTransportEntry (U v) x (canonicalRoute z) ca cb) s‖≤J z):
    ‖iteratedFDeriv ℝ k (fun v:E=>actualCanonicalGaugeCoefficient T (U v) R x y a b ca cb) s‖≤
      ∑'z:LiftVector,if endSigned x (canonicalRoute z)=y then H z*J z else 0:=by
  let Q:LiftVector→ℝ:=fun z=>if endSigned x (canonicalRoute z)=y then H z*J z else 0
  have hQ0:∀z,0≤Q z:=by
    intro z
    dsimp [Q]
    split
    · exact mul_nonneg (h0 z) (hJ z)
    · exact le_rfl
  have hQ:Summable Q:=Summable.of_nonneg_of_le hQ0
    (fun z=>by
      dsimp [Q]
      split
      · exact le_rfl
      · exact mul_nonneg (h0 z) (hJ z)) hH
  let f:(Fin 4→Fin (2*R+1))→E→ℝ:=fun u v=>
    let z:=boundedLiftVector R u
    if (canonicalRoute z).length≤R ∧ endSigned x (canonicalRoute z)=y then
      actualPhysicalFourierCoefficient T z a b*gaugeTransportEntry (U v) x (canonicalRoute z) ca cb else 0
  have hf:∀u,ContDiffAt ℝ k (f u) s:=by
    intro u
    let z:=boundedLiftVector R u
    change ContDiffAt ℝ k (fun v=>if (canonicalRoute z).length≤R ∧ endSigned x (canonicalRoute z)=y then
      actualPhysicalFourierCoefficient T z a b*gaugeTransportEntry (U v) x (canonicalRoute z) ca cb else 0) s
    split
    · exact contDiffAt_const.mul (hpath z)
    · exact contDiffAt_const
  have hb:∀u,‖iteratedFDeriv ℝ k (f u) s‖≤Q (boundedLiftVector R u):=by
    intro u
    let z:=boundedLiftVector R u
    change ‖iteratedFDeriv ℝ k (fun v=>if (canonicalRoute z).length≤R ∧ endSigned x (canonicalRoute z)=y then
      actualPhysicalFourierCoefficient T z a b*gaugeTransportEntry (U v) x (canonicalRoute z) ca cb else 0) s‖≤Q z
    by_cases h:endSigned x (canonicalRoute z)=y
    · by_cases hp:(canonicalRoute z).length≤R
      · simp only [Q,h,hp,and_self,if_true]
        change ‖iteratedFDeriv ℝ k (fun v=>actualPhysicalFourierCoefficient T z a b •
          gaugeTransportEntry (U v) x (canonicalRoute z) ca cb) s‖≤_
        rw [iteratedFDeriv_const_smul_apply' (hpath z),norm_smul,Real.norm_eq_abs]
        exact mul_le_mul (hc z) (hjet z) (norm_nonneg _) (h0 z)
      · simp only [Q,h,hp,false_and,if_true,if_false]
        by_cases hk:k=0
        · subst k;simp [norm_iteratedFDeriv_zero,mul_nonneg (h0 z) (hJ z)]
        · rw [iteratedFDeriv_const_of_ne hk];simpa [Q,h] using hQ0 z
    · simp only [Q,h,and_false,if_false]
      by_cases hk:k=0
      · subst k;simp [norm_iteratedFDeriv_zero]
      · rw [iteratedFDeriv_const_of_ne hk];simp
  have he:(fun v:E=>actualCanonicalGaugeCoefficient T (U v) R x y a b ca cb)=
      (fun v:E=>∑u,f u v):=by
    funext v
    unfold actualCanonicalGaugeCoefficient
    apply Finset.sum_congr rfl
    intro u _
    unfold f
    dsimp only
  rw [he,iteratedFDeriv_fun_sum_apply (fun u _=>hf u)]
  calc
    _≤∑u,‖iteratedFDeriv ℝ k (f u) s‖:=norm_sum_le _ _
    _≤∑u,Q (boundedLiftVector R u):=Finset.sum_le_sum (fun u _=>hb u)
    _≤_:=actualOldNativeRegisteredFiniteCoverPositiveSum432 Q hQ0 hQ R

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSameContourJetEntry432
