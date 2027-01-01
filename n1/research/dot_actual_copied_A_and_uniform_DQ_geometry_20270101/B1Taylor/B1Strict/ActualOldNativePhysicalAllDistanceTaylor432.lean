import ActualOldNativePhysicalQuarterFarTaylor432

/-! Complete deterministic all-distance short/far split of the
literal original A0/T rooted finite Taylor remainder. One
quarter-cell guard at the root suffices for all path lengths. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped Matrix BigOperators

theorem actualOldNativeA0PhysicalAllDistanceTaylor432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (w η:ℝ)(hη:0<η)(hηw:η<w)(hwU:w≤actualOldNativeA0UniformWidth432 J step.J κmin)
    (P:ℕ)(hP:P+2≤step.J)(r z:LiftVector)(p:List Step)(a b:Fin 4)
    (hr:∀j,|(r j:ℝ)|+(P:ℝ)≤(step.L:ℝ)/4):
    let S:=actualOldDiagonalHistory432 steps
    let F:=fun rr=>actualOrdinaryCellSymbol step.L (fun l q=>actualRegularA0Alias S step (fun i=>(q i:ℂ)) l) rr
    let K:=fun rr=>actualPhysicalFourierCoefficient (F rr) z a b
    let C:=Real.exp (2*w)*actualOldNativeA0UniformConstant432 J step.J κmin w*
          (∑'q:ℤ,actualHistIntegerWeight432 q)^4/(step.L:ℝ)^1*
          Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ))
    let Q:ℝ:=(2+Real.exp 1)*(6+2*Real.pi)
    let D:ℝ:=4*(p.length:ℝ)/(step.L:ℝ)
    |K (r+signedNet p)-actualOldPathTaylorPoly432 actualOldSignedStepLift432 p P K r|≤
      C*(Q^P+Real.exp (w*D)+(∑k∈Finset.range P,Q^k))*D^P:=by
  intro S F K C Q D
  have hLr:0<(step.L:ℝ):=by exact_mod_cast step.hL
  have hC0:=actualOldNativeA0UniformConstantNonnegative432 J step.J κmin w hmin
  have hC:0≤C:=by unfold C;positivity
  have hQ:0≤Q:=by unfold Q;positivity
  have hD:0≤D:=by unfold D;positivity
  have hsum:0≤∑k∈Finset.range P,Q^k:=Finset.sum_nonneg fun _ _=>pow_nonneg hQ _
  by_cases hfar:(step.L:ℝ)/4≤(p.length:ℝ)
  · have hr':∀j,|(r j:ℝ)|+(P:ℝ)≤(step.L:ℝ)/2:=fun j=>(hr j).trans (by linarith)
    have h:=actualOldNativeA0PhysicalQuarterFarTaylor432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs
      w η hη hηw hwU P hP r z p a b hr' hfar
    refine h.trans ?_
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hD _)
    apply mul_le_mul_of_nonneg_left _ hC
    linarith [pow_nonneg hQ P]
  · have hr':∀j,|(r j:ℝ)|+(p.length:ℝ)+(P:ℝ)≤(step.L:ℝ)/2:=fun j=>by
      have hh:=hr j
      linarith
    have h:=actualOldNativeA0PhysicalSignedPathTaylor432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs
      w η hη hηw hwU P hP r z p a b hr'
    have hEq:(Real.exp (2*w)*actualOldNativeA0UniformConstant432 J step.J κmin w*
        ((2+Real.exp 1)*(6+2*Real.pi))^P*(∑'q:ℤ,actualHistIntegerWeight432 q)^4/
        (step.L:ℝ)^(P+1)*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))*(p.length:ℝ)^P=
        C*Q^P*((p.length:ℝ)/(step.L:ℝ))^P:=by
      dsimp [C,Q]
      rw [pow_add,div_pow]
      field_simp [hLr.ne']
    rw [hEq] at h
    refine h.trans ?_
    have hD':(p.length:ℝ)/(step.L:ℝ)≤D:=by
      dsimp [D]
      apply div_le_div_of_nonneg_right _ hLr.le
      linarith [show 0≤(p.length:ℝ) by positivity]
    calc
      _≤C*Q^P*D^P:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hD' _) (mul_nonneg hC (pow_nonneg hQ _))
      _≤_:=by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hD _)
        apply mul_le_mul_of_nonneg_left _ hC
        linarith [Real.exp_nonneg (w*D)]

theorem actualOldNativeTPhysicalAllDistanceTaylor432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (w η:ℝ)(hη:0<η)(hηw:η<w)(hwU:w≤actualOldNativeTUniformWidth432 J step.J κmin)
    (P:ℕ)(hP:P+2≤step.J)(r z:LiftVector)(p:List Step)(a b:HistTwo)
    (hr:∀j,|(r j:ℝ)|+(P:ℝ)≤(step.L:ℝ)/4):
    let S:=actualOldDiagonalHistory432 steps
    let F:=fun rr=>actualOrdinaryCellSymbol step.L (fun l q=>actualRegularTAlias S step (fun i=>(q i:ℂ)) l) rr
    let K:=fun rr=>actualPhysicalFourierCoefficient (F rr) z a b
    let C:=Real.exp (2*w)*actualOldNativeTUniformConstant432 J step.J κmin w*
          (∑'q:ℤ,actualHistIntegerWeight432 q)^4/(step.L:ℝ)^2*
          Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ))
    let Q:ℝ:=(2+Real.exp 1)*(6+2*Real.pi)
    let D:ℝ:=4*(p.length:ℝ)/(step.L:ℝ)
    |K (r+signedNet p)-actualOldPathTaylorPoly432 actualOldSignedStepLift432 p P K r|≤
      C*(Q^P+Real.exp (w*D)+(∑k∈Finset.range P,Q^k))*D^P:=by
  intro S F K C Q D
  have hLr:0<(step.L:ℝ):=by exact_mod_cast step.hL
  have hC0:=actualOldNativeTUniformConstantNonnegative432 J step.J κmin w hmin
  have hC:0≤C:=by unfold C;positivity
  have hQ:0≤Q:=by unfold Q;positivity
  have hD:0≤D:=by unfold D;positivity
  have hsum:0≤∑k∈Finset.range P,Q^k:=Finset.sum_nonneg fun _ _=>pow_nonneg hQ _
  by_cases hfar:(step.L:ℝ)/4≤(p.length:ℝ)
  · have hr':∀j,|(r j:ℝ)|+(P:ℝ)≤(step.L:ℝ)/2:=fun j=>(hr j).trans (by linarith)
    have h:=actualOldNativeTPhysicalQuarterFarTaylor432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs
      w η hη hηw hwU P hP r z p a b hr' hfar
    refine h.trans ?_
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hD _)
    apply mul_le_mul_of_nonneg_left _ hC
    linarith [pow_nonneg hQ P]
  · have hr':∀j,|(r j:ℝ)|+(p.length:ℝ)+(P:ℝ)≤(step.L:ℝ)/2:=fun j=>by
      have hh:=hr j
      linarith
    have h:=actualOldNativeTPhysicalSignedPathTaylor432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs
      w η hη hηw hwU P hP r z p a b hr'
    have hEq:(Real.exp (2*w)*actualOldNativeTUniformConstant432 J step.J κmin w*
        ((2+Real.exp 1)*(6+2*Real.pi))^P*(∑'q:ℤ,actualHistIntegerWeight432 q)^4/
        (step.L:ℝ)^(P+2)*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))*(p.length:ℝ)^P=
        C*Q^P*((p.length:ℝ)/(step.L:ℝ))^P:=by
      dsimp [C,Q]
      rw [pow_add,div_pow]
      field_simp [hLr.ne']
    rw [hEq] at h
    refine h.trans ?_
    have hD':(p.length:ℝ)/(step.L:ℝ)≤D:=by
      dsimp [D]
      apply div_le_div_of_nonneg_right _ hLr.le
      linarith [show 0≤(p.length:ℝ) by positivity]
    calc
      _≤C*Q^P*D^P:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hD' _) (mul_nonneg hC (pow_nonneg hQ _))
      _≤_:=by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hD _)
        apply mul_le_mul_of_nonneg_left _ hC
        linarith [Real.exp_nonneg (w*D)]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeA0PhysicalAllDistanceTaylor432
#print axioms Step17Source.Occupied.Marked.actualOldNativeTPhysicalAllDistanceTaylor432
