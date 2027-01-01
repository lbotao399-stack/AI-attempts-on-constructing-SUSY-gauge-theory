import ActualOldNativeSameContourJetWeightedRows432
/-! Same-level physical contour with one literal source root
normalization Z(x), identical finite signed lift and exact endpoint
roster; no separate destination normalization. -/
noncomputable section
set_option maxHeartbeats 1200000
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix ContDiff
variable {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E]
variable {n:ℕ}[NeZero n]{A B:Type}[Fintype A][Fintype B]
local instance (p:Prop):Decidable p:=Classical.propDecidable p
local notation "S0"=>XuGap.ActualFiniteSU2OverlapU01.Site n

theorem actualOldNativeSameContourNormalizedWeightedPoint432
    (T:FlatSymbol A B)(U:E→Config n)(s:E)(R k:ℕ)(ρ:ℝ)(hρ:0≤ρ)
    (x y:S0)(a:A)(b:B)(ca cb:Fin 3)(Z:ℝ)(hZ:0<Z)(H J:LiftVector→ℝ)
    (hH:Summable (fun z=>H z*J z))(h0:∀z,0≤H z)(hJ:∀z,0≤J z)
    (hS:Summable (fun z=>H z*J z*Real.exp (ρ*(actualOrdinaryEllCoverLength432 z:ℝ))))
    (hc:∀z,|actualPhysicalFourierCoefficient T z a b|≤H z)
    (hpath:∀z,ContDiffAt ℝ k (fun v=>gaugeTransportEntry (U v) x (canonicalRoute z) ca cb) s)
    (hjet:∀z,‖iteratedFDeriv ℝ k (fun v=>gaugeTransportEntry (U v) x (canonicalRoute z) ca cb) s‖≤Z*J z):
    (‖iteratedFDeriv ℝ k (fun v:E=>actualCanonicalGaugeCoefficient T (U v) R x y a b ca cb) s‖/Z)*
      Real.exp (ρ*(nativeSupDist (toNativeSite x) (toNativeSite y):ℝ))≤
      ∑'z:LiftVector,if endSigned x (canonicalRoute z)=y then
        H z*J z*Real.exp (ρ*(actualOrdinaryEllCoverLength432 z:ℝ)) else 0:=by
  let J0:=fun z:LiftVector=>Z*J z
  have hH0:Summable (fun z=>H z*J0 z):=by
    have hEq:(fun z:LiftVector=>H z*J0 z)=(fun z=>Z*(H z*J z)):=by
      funext z;unfold J0;ring
    rw [hEq]
    exact hH.mul_left Z
  have hS0:Summable (fun z=>H z*J0 z*Real.exp (ρ*(actualOrdinaryEllCoverLength432 z:ℝ))):=by
    have hEq:(fun z:LiftVector=>H z*J0 z*Real.exp (ρ*(actualOrdinaryEllCoverLength432 z:ℝ)))=
        (fun z=>Z*(H z*J z*Real.exp (ρ*(actualOrdinaryEllCoverLength432 z:ℝ)))):=by
      funext z;unfold J0;ring
    rw [hEq]
    exact hS.mul_left Z
  have hh:=actualOldNativeSameContourJetWeightedPoint432 T U s R k ρ hρ x y a b ca cb H J0 hH0 h0
    (fun z=>mul_nonneg hZ.le (hJ z)) hS0 hc hpath hjet
  have he:(∑'z:LiftVector,if endSigned x (canonicalRoute z)=y then
        H z*J0 z*Real.exp (ρ*(actualOrdinaryEllCoverLength432 z:ℝ)) else 0)=
      Z*(∑'z:LiftVector,if endSigned x (canonicalRoute z)=y then
        H z*J z*Real.exp (ρ*(actualOrdinaryEllCoverLength432 z:ℝ)) else 0):=by
    rw [←tsum_mul_left]
    apply tsum_congr
    intro z
    by_cases hz:endSigned x (canonicalRoute z)=y <;> simp [hz,J0] <;> ring
  rw [he] at hh
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hZ).2 (hh.trans_eq (by ring))

theorem actualOldNativeSameContourNormalizedWeightedRows432
    (T:FlatSymbol A B)(U:E→Config n)(s:E)(R k:ℕ)(ρ:ℝ)(hρ:0≤ρ)
    (Z:S0→ℝ)(hZ:∀x,0<Z x)(H J:LiftVector→ℝ)
    (hH:Summable (fun z=>H z*J z))(h0:∀z,0≤H z)(hJ:∀z,0≤J z)
    (hS:Summable (fun z=>H z*J z*Real.exp (ρ*(actualOrdinaryEllCoverLength432 z:ℝ))))
    (hc:∀z a b,|actualPhysicalFourierCoefficient T z a b|≤H z)
    (hpath:∀x z ca cb,ContDiffAt ℝ k (fun v=>gaugeTransportEntry (U v) x (canonicalRoute z) ca cb) s)
    (hjet:∀x z ca cb,‖iteratedFDeriv ℝ k (fun v=>gaugeTransportEntry (U v) x (canonicalRoute z) ca cb) s‖≤Z x*J z):
    (∀x:S0,∀a:A,∀ca:Fin 3,
      ∑y:S0×B×Fin 3,
        (‖iteratedFDeriv ℝ k (fun v:E=>actualCanonicalGaugeCoefficient T (U v) R x y.1 a y.2.1 ca y.2.2) s‖/Z x)*
          Real.exp (ρ*(nativeSupDist (toNativeSite x) (toNativeSite y.1):ℝ))≤
        (Fintype.card (B×Fin 3):ℝ)*∑'z:LiftVector,H z*J z*Real.exp (ρ*(actualOrdinaryEllCoverLength432 z:ℝ)))∧
    (∀y:S0,∀b:B,∀cb:Fin 3,
      ∑x:S0×A×Fin 3,
        (‖iteratedFDeriv ℝ k (fun v:E=>actualCanonicalGaugeCoefficient T (U v) R x.1 y x.2.1 b x.2.2 cb) s‖/Z x.1)*
          Real.exp (ρ*(nativeSupDist (toNativeSite x.1) (toNativeSite y):ℝ))≤
        (Fintype.card (A×Fin 3):ℝ)*∑'z:LiftVector,H z*J z*Real.exp (ρ*(actualOrdinaryEllCoverLength432 z:ℝ))):=by
  let Q:=fun z:LiftVector=>H z*J z*Real.exp (ρ*(actualOrdinaryEllCoverLength432 z:ℝ))
  have hQ0:∀z,0≤Q z:=fun z=>mul_nonneg (mul_nonneg (h0 z) (hJ z)) (Real.exp_nonneg _)
  let W:=fun (x y:S0)(a:A)(b:B)(ca cb:Fin 3)=>
    (‖iteratedFDeriv ℝ k (fun v:E=>actualCanonicalGaugeCoefficient T (U v) R x y a b ca cb) s‖/Z x)*
      Real.exp (ρ*(nativeSupDist (toNativeSite x) (toNativeSite y):ℝ))
  let C:=fun (x y:S0)=>∑'z:LiftVector,if endSigned x (canonicalRoute z)=y then Q z else 0
  have hp(x y:S0)(a:A)(b:B)(ca cb:Fin 3):W x y a b ca cb≤C x y:=
    actualOldNativeSameContourNormalizedWeightedPoint432 T U s R k ρ hρ x y a b ca cb
      (Z x) (hZ x) H J hH h0 hJ hS (fun z=>hc z a b) (fun z=>hpath x z ca cb) (fun z=>hjet x z ca cb)
  constructor
  · intro x a ca
    change (∑y:S0×B×Fin 3,W x y.1 a y.2.1 ca y.2.2)≤(Fintype.card (B×Fin 3):ℝ)*∑'z:LiftVector,Q z
    calc
      _≤∑y:S0×B×Fin 3,C x y.1:=Finset.sum_le_sum (fun y _=>hp x y.1 a y.2.1 ca y.2.2)
      _≤_:=actualOldNativeSameLevelRowIndicatorMass432 (E:=B×Fin 3) x Q hS hQ0
  · intro y b cb
    change (∑x:S0×A×Fin 3,W x.1 y x.2.1 b x.2.2 cb)≤(Fintype.card (A×Fin 3):ℝ)*∑'z:LiftVector,Q z
    calc
      _≤∑x:S0×A×Fin 3,C x.1 y:=Finset.sum_le_sum (fun x _=>hp x.1 y x.2.1 b x.2.2 cb)
      _≤_:=actualOldNativeSameLevelColumnIndicatorMass432 (E:=A×Fin 3) y Q hS hQ0
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSameContourNormalizedWeightedPoint432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSameContourNormalizedWeightedRows432
