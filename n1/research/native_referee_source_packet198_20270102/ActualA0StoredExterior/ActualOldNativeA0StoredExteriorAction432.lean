import ActualOldNativeA0StoredDifferenceAction432
import ActualOldOrdinaryStationaryRootCoeffShell432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
variable {N M:ℕ+}
local instance exteriorN:NeZero N.val:=⟨N.ne_zero⟩
local instance exteriorM:NeZero M.val:=⟨M.ne_zero⟩

def actualOldNativeA0StoredExterior432(step:ActualOrdinaryHistoryStep)(steps:List ActualOrdinaryHistoryStep)
    (B:RawTopPhysicalPotential432 M.val)(x:Site N.val)(I:HistFace 2)(c:Fin 3):ℝ:=
  ∑i:Fin 4,∑a:Fin 4,(actualHistD1Coeff432 I i a:ℝ)*
    (rawTopOriginalNativeStationaryA0432 N M steps step B (advance x a,i) c-
      rawTopOriginalNativeStationaryA0432 N M steps step B (x,i) c)

theorem actualOldNativeA0StoredExteriorAction432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)(hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)
    (hJK:step.J≤J)(hKJ:J≤step.J+1)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (hn:N.val=step.L*M.val)(B:RawTopPhysicalPotential432 M.val)(x:Site N.val)(I:HistFace 2)(c:Fin 3):
    actualOldNativeA0StoredExterior432 step steps B x I c=
      ∑'z:LiftVector,∑j:Fin 4,actualOldNativeA0CurlLiftCoeff432 (actualOldDiagonalHistory432 steps) step
        (actualA0CenteredResidueLift432 step (actualA0OriginalNativeRegisteredResidue432 step x)) z I j*
        B (rawTopNativeA0PhysicalEndpoint432 (M:=M) step x z,j) c:=by
  let S:=actualOldDiagonalHistory432 steps
  let r:=actualA0CenteredResidueLift432 step (actualA0OriginalNativeRegisteredResidue432 step x)
  let w:=actualOldNativeA0UniformWidth432 J step.J κmin
  let η:=w/2
  let C:=actualOldNativeA0CurlConstant432 J step.J κmin w/(step.L:ℝ)^2
  let f:Fin 4→Fin 4→Fin 4→LiftVector→ℝ:=fun i a j z=>actualOldNativeA0CurlDiffCoeff432 S step r z a i j
  let b:Fin 4→LiftVector→ℝ:=fun j z=>B (rawTopNativeA0PhysicalEndpoint432 (M:=M) step x z,j) c
  let s:Fin 4→Fin 4→ℝ:=fun i a=>(actualHistD1Coeff432 I i a:ℝ)
  have hw:0<w:=actualOldNativeA0UniformWidthPositive432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs
  have hη:0<η:=by dsimp [η];linarith
  have hηw:η<w:=by dsimp [η];linarith
  have hCap(i a j:Fin 4)(z:LiftVector):|f i a j z|≤C*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)):=by
    simpa [f,actualOldNativeA0CurlDiffCoeff432,actualOldNativeA0CurlDiffScalar432,actualOldNativeA0CurlConstant432,C,S] using
      actualOldNativeA0UniformPhysicalFineFourier432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs w η hη hηw le_rfl [a] (by simp;omega) r z (rawTopNativeDirectA0CenteredLiftBound432 step _) i j
  have hC0:=actualOldNativeA0UniformConstantNonnegative432 J step.J κmin w hmin
  have hC:0≤C:=by dsimp [C,actualOldNativeA0CurlConstant432];positivity
  have hAbs(i a j:Fin 4):Summable (fun z=>|f i a j z|):=
    actualOldOrdinaryStationaryRootCoeffAbs432 (f i a j) C η hC hη (hCap i a j)
  have hEach(i a j:Fin 4):Summable (fun z=>f i a j z*b j z):=by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ ((hAbs i a j).mul_right (actualOldOrdinaryStationaryCochainMass432 (fun e=>B e c)))
    intro z;rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (actualOldOrdinaryStationaryStoredCochainBound432 (fun e=>B e c) _) (abs_nonneg _)
  have hSum(i a:Fin 4):Summable (fun z=>∑j:Fin 4,f i a j z*b j z):=by
    simpa only [Finset.sum_apply] using (summable_sum fun j (_:j∈(Finset.univ:Finset (Fin 4)))=>hEach i a j)
  have hSumA(i:Fin 4):Summable (fun z=>∑a:Fin 4,s i a*(∑j:Fin 4,f i a j z*b j z)):=by
    simpa only [Finset.sum_apply] using (summable_sum fun a (_:a∈(Finset.univ:Finset (Fin 4)))=>(hSum i a).mul_left (s i a))
  unfold actualOldNativeA0StoredExterior432
  simp_rw [actualOldNativeA0StoredDifferenceAction432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs hn B x]
  change (∑i:Fin 4,∑a:Fin 4,s i a*(∑'z:LiftVector,∑j:Fin 4,f i a j z*b j z))=_
  simp_rw [←tsum_mul_left]
  simp_rw [←Summable.tsum_finsetSum (fun a _=>(hSum _ a).mul_left (s _ a))]
  rw [←Summable.tsum_finsetSum (fun i _=>hSumA i)]
  apply tsum_congr
  intro z
  simp_rw [actualOldNativeA0CurlLiftCoeffSum432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs w hw le_rfl]
  change (∑i:Fin 4,∑a:Fin 4,s i a*(∑j:Fin 4,f i a j z*b j z))=
    ∑j:Fin 4,(∑i:Fin 4,∑a:Fin 4,s i a*f i a j z)*b j z
  simp_rw [Finset.mul_sum,Finset.sum_mul,mul_assoc]
  calc
    (∑i:Fin 4,∑a:Fin 4,∑j:Fin 4,s i a*(f i a j z*b j z))=
      ∑i:Fin 4,∑j:Fin 4,∑a:Fin 4,s i a*(f i a j z*b j z):=by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
    _=_:=Finset.sum_comm
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeA0StoredExteriorAction432
