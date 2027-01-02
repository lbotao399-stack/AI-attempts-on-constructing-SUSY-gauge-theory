import ActualOldOrdinaryOriginalCompressionEnvelope432
import ActualOldOrdinaryOriginalColumnGroupedMass432
/-! Actual original variable column envelope. Its raw/flat mass
at rates a,2a,4a is bounded by the value at 4a. Grouped mass
is the actual same-field local Stokes column price, not a
fitted rectangular matrix. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualNativeCurvatureChord851 XuGap.ActualReplicaPlaquette851 XuGap.ActualU1GaugeAdmissionU01
open scoped Matrix BigOperators ENNReal
set_option maxHeartbeats 1300000
variable {N M:ℕ}[NeZero N][NeZero M]{Read:Type}
open ActualOldOrdinaryOriginalRatePair432

theorem actualOldOrdinaryOriginalColumnEnvelope432(L m:ℕ)(hL:0<L)(hNM:N=L*M)
    (U:Config N)(cut:Fin 4→ZMod N)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)
    (a T:ℝ)(ha:0≤a)(hT:0≤T)
    (hWeak:∀v:XuGap.ActualFiniteSU2OverlapU01.Site N,∀i j:Fin 4,chord (plaquetteGroup U v i j)≤T):
    let S:=actualOldOrdinaryOriginalColumnRatePair432 (N:=N) (M:=M) L m (actualOldOrdinaryOriginalTupleField432 U) cut readF
    let C:=ENNReal.ofReal (3*(L:ℝ)*Real.sqrt L*Real.exp ((2*(2*a))*(4*m*L)))
    let D:=ENNReal.ofReal (3*(L:ℝ)*Real.sqrt L*(4*((12*m*L:ℕ):ℝ)^2*T)*Real.exp (a*(8*m*L)))
    Envelope S U readF a C D:=by
  let S:=actualOldOrdinaryOriginalColumnRatePair432 (N:=N) (M:=M) L m (actualOldOrdinaryOriginalTupleField432 U) cut readF
  let C:=ENNReal.ofReal (3*(L:ℝ)*Real.sqrt L*Real.exp ((2*(2*a))*(4*m*L)))
  let D:=ENNReal.ofReal (3*(L:ℝ)*Real.sqrt L*(4*((12*m*L:ℕ):ℝ)^2*T)*Real.exp (a*(8*m*L)))
  have hm(V:((Fin 4→ZMod N)×Fin 4)→SU2)(r:ℝ)(hr:0≤r)(hs:r≤2*(2*a)):
      actualOldOrdinaryPathMassCap432 (actualOldOrdinaryOriginalVariableColumnBank432 N M L m V cut readF r) C:=by
    have hC:ENNReal.ofReal (3*(L:ℝ)*Real.sqrt L*Real.exp (r*(4*m*L)))≤C:=by
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs (by positivity))
    constructor
    · intro i c;exact ((actualOldOrdinaryOriginalVariableColumnMass432 N M L m V cut readF r hr hL hNM i (0,0) c).1).trans hC
    · intro j e;exact ((actualOldOrdinaryOriginalVariableColumnMass432 N M L m V cut readF r hr hL hNM (0,0) j e).2).trans hC
  have hG:actualOldOrdinaryPathMassCap432 (S.grouped U readF a) D:=by
    constructor
    · intro i c;exact (actualOldOrdinaryOriginalColumnGroupedMass432 M L m U cut readF a T ha hT hL hNM (fun x v _=>hWeak v) i (0,0) c).1
    · intro j e;exact (actualOldOrdinaryOriginalColumnGroupedMass432 M L m U cut readF a T ha hT hL hNM (fun x v _=>hWeak v) (0,0) j e).2
  exact ⟨hm _ a ha (by linarith),hm _ (2*a) (by positivity) (by linarith),hm _ (2*(2*a)) (by positivity) le_rfl,
    hm _ a ha (by linarith),hm _ (2*a) (by positivity) (by linarith),hm _ (2*(2*a)) (by positivity) le_rfl,hG⟩
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalColumnEnvelope432
