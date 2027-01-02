import ActualOldNativeA0StoredDifferenceCoeff432
import Step05ActualNativeA0AdmittedCoeffAbs432
import ActualOldOrdinaryStationaryRootedEvalPrice432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
variable {N M:ℕ+}
local instance diffActionN:NeZero N.val:=⟨N.ne_zero⟩
local instance diffActionM:NeZero M.val:=⟨M.ne_zero⟩
theorem actualOldNativeA0CenteredRegisteredAbs432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)(hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)
    (hJK:step.J≤J)(hKJ:J≤step.J+1)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (x:Site N.val)(i j:Fin 4):
    Summable (fun z:LiftVector=>|actualA0LiteralCenteredPhysicalCoeff432 (actualOldDiagonalHistory432 steps) step
      (actualA0OriginalNativeRegisteredResidue432 step x) i j z|):=
  rawTopNativeA0AdmittedCoeffAbs432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs _
    (rawTopNativeDirectA0CenteredLiftBound432 step _) i j

theorem actualOldNativeA0StoredDifferenceAction432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)(hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)
    (hJK:step.J≤J)(hKJ:J≤step.J+1)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (hn:N.val=step.L*M.val)(B:RawTopPhysicalPotential432 M.val)(x:Site N.val)(a i:Fin 4)(c:Fin 3):
    rawTopOriginalNativeStationaryA0432 N M steps step B (advance x a,i) c-
      rawTopOriginalNativeStationaryA0432 N M steps step B (x,i) c=
      ∑'z:LiftVector,∑j:Fin 4,
        actualOldNativeA0CurlDiffCoeff432 (actualOldDiagonalHistory432 steps) step
          (actualA0CenteredResidueLift432 step (actualA0OriginalNativeRegisteredResidue432 step x)) z a i j*
          B (rawTopNativeA0PhysicalEndpoint432 (M:=M) step x z,j) c:=by
  let S:=actualOldDiagonalHistory432 steps
  let r:=actualA0CenteredResidueLift432 step (actualA0OriginalNativeRegisteredResidue432 step x)
  let b:LiftVector→Fin 4→ℝ:=fun z j=>B (rawTopNativeA0PhysicalEndpoint432 (M:=M) step x z,j) c
  let F:LiftVector→Fin 4→ℝ:=fun z j=>actualOldNativeA0UnrestrictedCoeff432 S step (r+Pi.single a 1) z i j
  let G:LiftVector→Fin 4→ℝ:=fun z j=>actualOldNativeA0UnrestrictedCoeff432 S step r z i j
  have hG(j:Fin 4):Summable (fun z=>|G z j|):=by
    simp_rw [G,r,actualOldNativeA0RegisteredCoeff432]
    exact actualOldNativeA0CenteredRegisteredAbs432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs x i j
  have hF(j:Fin 4):Summable (fun z=>|F z j|):=by
    simp_rw [F,r,actualOldNativeA0StoredAdvanceCoeff432 S step hn x]
    let E:LiftVector≃LiftVector:=Equiv.subRight (actualOldNativeA0DigitCarry432 step x a)
    exact E.summable_iff.mpr (actualOldNativeA0CenteredRegisteredAbs432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs (advance x a) i j)
  have hs (H:LiftVector→Fin 4→ℝ)(hH:∀j:Fin 4,Summable (fun z=>|H z j|)):
      Summable (fun z=>∑j:Fin 4,H z j*b z j):=by
    have hEach(j:Fin 4):Summable (fun z:LiftVector=>H z j*b z j):=by
      apply Summable.of_norm
      apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ ((hH j).mul_right (actualOldOrdinaryStationaryCochainMass432 (fun e=>B e c)))
      intro z
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_left (actualOldOrdinaryStationaryStoredCochainBound432 (fun e=>B e c) _) (abs_nonneg _)
    simpa only [Finset.sum_apply] using (summable_sum fun j (_:j∈(Finset.univ:Finset (Fin 4)))=>hEach j)
  have hAdv:=actualOldNativeA0StoredAdvanceAction432 steps step hn B x a i c
  rw [hAdv]
  have hNow:rawTopOriginalNativeStationaryA0432 N M steps step B (x,i) c=∑'z:LiftVector,∑j:Fin 4,G z j*b z j:=by
    unfold rawTopOriginalNativeStationaryA0432
    apply tsum_congr
    intro z
    apply Finset.sum_congr rfl
    intro j _
    simp only [G,r,b,actualOldNativeA0RegisteredCoeff432]
    rfl
  rw [hNow,←(hs F hF).tsum_sub (hs G hG)]
  let w:=actualOldNativeA0UniformWidth432 J step.J κmin
  have hw:0<w:=actualOldNativeA0UniformWidthPositive432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs
  apply tsum_congr
  intro z
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [←sub_mul]
  rw [show F z j-G z j=actualOldNativeA0CurlDiffCoeff432 S step r z a i j from
    actualOldNativeA0DifferenceCoeffEq432 S step r z a i j
      (actualOldNativeA0UnrestrictedCoeffIntegrable432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs w hw le_rfl r z i j)
      (actualOldNativeA0UnrestrictedCoeffIntegrable432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs w hw le_rfl (r+Pi.single a 1) z i j)]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeA0CenteredRegisteredAbs432
#print axioms Step17Source.Occupied.Marked.actualOldNativeA0StoredDifferenceAction432
