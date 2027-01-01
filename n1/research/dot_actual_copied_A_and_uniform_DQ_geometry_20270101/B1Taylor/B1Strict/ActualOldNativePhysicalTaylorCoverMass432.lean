import ActualOldNativePhysicalAllDistanceTaylor432

/-! Complete weighted covering sum of the actual literal Taylor
remainder. The fixed before-L pointwise price populates the
absolute Fourier sum using the true four-axis signed geometric mass. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped Matrix BigOperators

theorem actualOldTaylorRemainderCoverSum432(g:LiftVector→ℝ)(η B:ℝ)(hη:0<η)(hB:0≤B)
    (h:∀z,|g z|≤B*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ))):
    Summable (fun z=>|g z| *actualA0NativeRootWeight432 η z)∧
      (∑'z,|g z| *actualA0NativeRootWeight432 η z)≤
        B*((1+Real.exp (-(η/2)))/(1-Real.exp (-(η/2))))^4:=by
  let u:=fun z:LiftVector=>|g z| *actualA0NativeRootWeight432 η z
  let v:=actualA0NativeRootScalarPrice432 η B
  have hv:Summable v:=actualA0NativeRootScalarSummable432 η B hη
  have hu0:0≤u:=fun z=>mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have huv:∀z,u z≤v z:=by
    intro z
    calc
      _≤(B*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))*actualA0NativeRootWeight432 η z:=
        mul_le_mul_of_nonneg_right (h z) (Real.exp_pos _).le
      _=v z:=by
        unfold v actualA0NativeRootScalarPrice432 actualA0NativeRootWeight432
        rw [mul_assoc,←Real.exp_add]
        congr 1
        all_goals ring_nf
  have hu:=Summable.of_nonneg_of_le hu0 huv hv
  exact ⟨hu,(hu.tsum_le_tsum huv hv).trans_eq (actualA0NativeRootScalarMass432 η B hη)⟩

theorem actualOldNativeA0PhysicalAllDistanceTaylorCoverMass432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (w η:ℝ)(hη:0<η)(hηw:η<w)(hwU:w≤actualOldNativeA0UniformWidth432 J step.J κmin)
    (P:ℕ)(hP:P+2≤step.J)(r:LiftVector)(p:List Step)(a b:Fin 4)
    (hr:∀j,|(r j:ℝ)|+(P:ℝ)≤(step.L:ℝ)/4):
    let S:=actualOldDiagonalHistory432 steps
    let F:=fun rr=>actualOrdinaryCellSymbol step.L (fun l q=>actualRegularA0Alias S step (fun i=>(q i:ℂ)) l) rr
    let K:=fun z rr=>actualPhysicalFourierCoefficient (F rr) z a b
    let C:=Real.exp (2*w)*actualOldNativeA0UniformConstant432 J step.J κmin w*
          (∑'q:ℤ,actualHistIntegerWeight432 q)^4/(step.L:ℝ)^1
    let Q:ℝ:=(2+Real.exp 1)*(6+2*Real.pi)
    let D:ℝ:=4*(p.length:ℝ)/(step.L:ℝ)
    let B:=C*(Q^P+Real.exp (w*D)+(∑k∈Finset.range P,Q^k))*D^P
    let g:=fun z=>K z (r+signedNet p)-actualOldPathTaylorPoly432 actualOldSignedStepLift432 p P (K z) r
    Summable (fun z=>|g z| *actualA0NativeRootWeight432 η z)∧
      (∑'z,|g z| *actualA0NativeRootWeight432 η z)≤
        B*((1+Real.exp (-(η/2)))/(1-Real.exp (-(η/2))))^4:=by
  intro S F K C Q D B g
  have hC0:=actualOldNativeA0UniformConstantNonnegative432 J step.J κmin w hmin
  have hC:0≤C:=by unfold C;positivity
  have hQ:0≤Q:=by unfold Q;positivity
  have hD:0≤D:=by unfold D;positivity
  have hB:0≤B:=by unfold B;positivity
  apply actualOldTaylorRemainderCoverSum432 g η B hη hB
  intro z
  have hh:=actualOldNativeA0PhysicalAllDistanceTaylor432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs
      w η hη hηw hwU P hP r z p a b hr
  refine hh.trans_eq ?_
  dsimp [B,C,Q,D]
  ring

theorem actualOldNativeTPhysicalAllDistanceTaylorCoverMass432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (w η:ℝ)(hη:0<η)(hηw:η<w)(hwU:w≤actualOldNativeTUniformWidth432 J step.J κmin)
    (P:ℕ)(hP:P+2≤step.J)(r:LiftVector)(p:List Step)(a b:HistTwo)
    (hr:∀j,|(r j:ℝ)|+(P:ℝ)≤(step.L:ℝ)/4):
    let S:=actualOldDiagonalHistory432 steps
    let F:=fun rr=>actualOrdinaryCellSymbol step.L (fun l q=>actualRegularTAlias S step (fun i=>(q i:ℂ)) l) rr
    let K:=fun z rr=>actualPhysicalFourierCoefficient (F rr) z a b
    let C:=Real.exp (2*w)*actualOldNativeTUniformConstant432 J step.J κmin w*
          (∑'q:ℤ,actualHistIntegerWeight432 q)^4/(step.L:ℝ)^2
    let Q:ℝ:=(2+Real.exp 1)*(6+2*Real.pi)
    let D:ℝ:=4*(p.length:ℝ)/(step.L:ℝ)
    let B:=C*(Q^P+Real.exp (w*D)+(∑k∈Finset.range P,Q^k))*D^P
    let g:=fun z=>K z (r+signedNet p)-actualOldPathTaylorPoly432 actualOldSignedStepLift432 p P (K z) r
    Summable (fun z=>|g z| *actualA0NativeRootWeight432 η z)∧
      (∑'z,|g z| *actualA0NativeRootWeight432 η z)≤
        B*((1+Real.exp (-(η/2)))/(1-Real.exp (-(η/2))))^4:=by
  intro S F K C Q D B g
  have hC0:=actualOldNativeTUniformConstantNonnegative432 J step.J κmin w hmin
  have hC:0≤C:=by unfold C;positivity
  have hQ:0≤Q:=by unfold Q;positivity
  have hD:0≤D:=by unfold D;positivity
  have hB:0≤B:=by unfold B;positivity
  apply actualOldTaylorRemainderCoverSum432 g η B hη hB
  intro z
  have hh:=actualOldNativeTPhysicalAllDistanceTaylor432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs
      w η hη hηw hwU P hP r z p a b hr
  refine hh.trans_eq ?_
  dsimp [B,C,Q,D]
  ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeA0PhysicalAllDistanceTaylorCoverMass432
#print axioms Step17Source.Occupied.Marked.actualOldNativeTPhysicalAllDistanceTaylorCoverMass432
