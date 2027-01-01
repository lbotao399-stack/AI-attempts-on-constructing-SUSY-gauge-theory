import ActualOldNativeTRootIncidence432

/-! Uniform quantitative original corrected T root incidence at actual modular
physical coordinates. The existing exact root coefficient is now
populated by the literal before-L Fourier price, no fixed-cell constant. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators

def actualOldNativeTRootConstant432(J K:ℕ)(κmin w:ℝ):ℝ:=
  Real.exp (2*w)*actualOldNativeTUniformConstant432 J K κmin w*
    (∑'z:ℤ,actualHistIntegerWeight432 z)^4

theorem actualOldNativeTRootConstantNonnegative432(J K:ℕ)(κmin w:ℝ)(hmin:0<κmin):
    0≤actualOldNativeTRootConstant432 J K κmin w:=by
  have h:=actualOldNativeTUniformConstantNonnegative432 J K κmin w hmin
  unfold actualOldNativeTRootConstant432
  positivity

theorem actualOldNativeTCenteredReadPrice432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (w η:ℝ)(hη:0<η)(hηw:η<w)(hwU:w≤actualOldNativeTUniformWidth432 J step.J κmin)
    (n:ℕ)(x:Fin 4→ZMod n)(i j:HistTwo)(z:LiftVector):
    |actualTLiteralNativeCenteredPhysicalCoeff432 (actualOldDiagonalHistory432 steps) step x i j z|≤
      actualOldNativeTRootConstant432 J step.J κmin w/(step.L:ℝ)^2*
        Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)):=by
  let r:=actualA0CenteredResidueLift432 step (actualA0PhysicalResidueDigit432 step x)
  have hr:∀i,|(r i:ℝ)|≤(step.L:ℝ)/2:=by
    intro i
    have h:=actualHistAliasOffsetBound432 step.L hOdd (actualA0PhysicalResidueDigit432 step x) i
    have he:(r i:ℝ)=actualHistAliasRealOffset432 step.L (actualA0PhysicalResidueDigit432 step x) i:=by
      unfold r actualA0CenteredResidueLift432 actualHistAliasRealOffset432 actualHistAliasOffset432
      push_cast
      rfl
    rw [he]
    exact h.trans (by linarith)
  have h:=actualOldNativeTUniformPhysicalFineFourier432 J steps step hA hJ hOdd hL hK hJK hKJ
      κmin hmin hκ hκs w η hη hηw hwU [] (by simp;omega) r z hr i j
  have hEq:actualTLiteralNativeCenteredPhysicalCoeff432 (actualOldDiagonalHistory432 steps) step x i j z=
    actualPhysicalFourierCoefficient (actualOrdinaryCellSymbol step.L (fun l q=>actualRegularTAlias
      (actualOldDiagonalHistory432 steps) step (fun i=>(q i:ℂ)) l) r) z i j:=rfl
  rw [hEq]
  simpa [actualOldTOrderedFineDiff432,actualOldNativeTRootConstant432] using h

theorem actualOldNativeTUniformRootPrice432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (w η:ℝ)(hη:0<η)(hηw:η<w)(hwU:w≤actualOldNativeTUniformWidth432 J step.J κmin)
    (N M:ℕ+)(hNM:N.val=step.L*M.val):
    let S:=actualOldDiagonalHistory432 steps
    let C:=actualOldNativeTRootConstant432 J step.J κmin w
    let G:=((1+Real.exp (-(η/2)))/(1-Real.exp (-(η/2))))^4
    (∀x:TNativeRootSlot432 N,
      Summable (fun z:LiftVector=>∑y:TNativeRootSlot432 M,
        |actualTNativeRootCoeff432 step S x y z| *actualA0NativeRootWeight432 η z)∧
      (∑'z:LiftVector,∑y:TNativeRootSlot432 M,
        |actualTNativeRootCoeff432 step S x y z| *actualA0NativeRootWeight432 η z)≤6*C*G/(step.L:ℝ)^2) ∧
    (∀y:TNativeRootSlot432 M,
      Summable (fun z:LiftVector=>∑x:TNativeRootSlot432 N,
        |actualTNativeRootCoeff432 step S x y z| *actualA0NativeRootWeight432 η z)∧
      (∑'z:LiftVector,∑x:TNativeRootSlot432 N,
        |actualTNativeRootCoeff432 step S x y z| *actualA0NativeRootWeight432 η z)≤
          6*(step.L:ℝ)^2*C*G):=by
  intro S C G
  have hLp:0<(step.L:ℝ):=by exact_mod_cast step.hL
  have hC:0≤C:=actualOldNativeTRootConstantNonnegative432 J step.J κmin w hmin
  have hP:∀(x:A0NativeSite432 N)(i j:HistTwo)(z:LiftVector),
      |actualTLiteralNativeCenteredPhysicalCoeff432 S step x i j z|≤
        (C/(step.L:ℝ)^2)*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)):=fun x i j z=>
      actualOldNativeTCenteredReadPrice432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs w η
        hη hηw hwU N.val x i j z
  constructor
  · intro x
    obtain ⟨hs,hb⟩:=actualTNativeRootCompleteRow432 step S η (C/(step.L:ℝ)^2) hη hP x
    exact ⟨hs,hb.trans_eq (by ring)⟩
  · intro y
    obtain ⟨hs,hb⟩:=actualTNativeRootCompleteColumn432 step hNM S η (C/(step.L:ℝ)^2) hη
      (div_nonneg hC (sq_nonneg _)) hP y
    exact ⟨hs,hb.trans_eq (by
      change 6*(step.L:ℝ)^4*(C/(step.L:ℝ)^2*G)=6*(step.L:ℝ)^2*C*G
      field_simp [hLp.ne'])⟩
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeTCenteredReadPrice432
#print axioms Step17Source.Occupied.Marked.actualOldNativeTUniformRootPrice432
