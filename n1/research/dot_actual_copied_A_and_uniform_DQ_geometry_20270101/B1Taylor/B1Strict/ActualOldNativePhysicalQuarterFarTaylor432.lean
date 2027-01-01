import ActualOldNativePhysicalFarTaylor432

/-! Literal actual A0/T long-path remainder bound. The original
far-distance argument compares the same unexpanded coefficient
and its fixed total-order polynomial; no arbitrary interpolation
or centered lift assumption on the endpoint. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped Matrix BigOperators

theorem actualOldNativeA0PhysicalQuarterFarTaylor432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (w η:ℝ)(hη:0<η)(hηw:η<w)(hwU:w≤actualOldNativeA0UniformWidth432 J step.J κmin)
    (P:ℕ)(hP:P+2≤step.J)(r z:LiftVector)(p:List Step)(a b:Fin 4)
    (hr:∀j,|(r j:ℝ)|+(P:ℝ)≤(step.L:ℝ)/2)
    (hFar:(step.L:ℝ)/4≤(p.length:ℝ)):
    let S:=actualOldDiagonalHistory432 steps
    let F:=fun rr=>actualOrdinaryCellSymbol step.L (fun l q=>actualRegularA0Alias S step (fun i=>(q i:ℂ)) l) rr
    let K:=fun rr=>actualPhysicalFourierCoefficient (F rr) z a b
    let C:=Real.exp (2*w)*actualOldNativeA0UniformConstant432 J step.J κmin w*
          (∑'q:ℤ,actualHistIntegerWeight432 q)^4/(step.L:ℝ)^1*
          Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ))
    let Q:ℝ:=(2+Real.exp 1)*(6+2*Real.pi)
    let D:ℝ:=4*(p.length:ℝ)/(step.L:ℝ)
    |K (r+signedNet p)-actualOldPathTaylorPoly432 actualOldSignedStepLift432 p P K r|≤
      C*(Real.exp (w*D)+(∑k∈Finset.range P,Q^k))*D^P:=by
  intro S F K C Q D
  have hLr:0<(step.L:ℝ):=by exact_mod_cast step.hL
  have hw:0<w:=hη.trans hηw
  have hC0:=actualOldNativeA0UniformConstantNonnegative432 J step.J κmin w hmin
  have hC:0≤C:=by unfold C;positivity
  have hQ:0≤Q:=by unfold Q;positivity
  have hD:1≤D:=(le_div_iff₀ hLr).2 (by linarith)
  have hkern:|K (actualOldPathPoint432 actualOldSignedStepLift432 r p)|≤C*Real.exp (w*D):=by
    rw [actualOldSignedPathPoint432]
    have hh:=actualOldNativeA0GlobalPhysicalFourier432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs
      w η hη hηw hwU (r+signedNet p) z a b
    have hp:=actualOldFarPathPhasePrice432 p r (step.L:ℝ) w hLr hw.le (fun j=>(le_add_of_nonneg_right (by positivity)).trans (hr j))
    refine hh.trans ?_
    have h:=mul_le_mul_of_nonneg_right hp
      (show 0≤actualOldNativeA0UniformConstant432 J step.J κmin w*
        (∑'q:ℤ,actualHistIntegerWeight432 q)^4/(step.L:ℝ)^1*
        Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)) by positivity)
    convert h using 1 <;> dsimp [C,D] <;> (try rw [show w*(4*(p.length:ℝ)/(step.L:ℝ))=4*w*(p.length:ℝ)/(step.L:ℝ) by ring]) <;> ring
  have hPoly:∀k<P,|actualOldPathHomogeneous432 actualOldSignedStepLift432 p k K r|≤C*Q^k*D^k:=by
    intro k hk
    have hrk:∀j,|(r j:ℝ)|+(k:ℝ)≤(step.L:ℝ)/2:=fun j=>
      (add_le_add le_rfl (by exact_mod_cast Nat.le_of_lt hk)).trans (hr j)
    have hh:=actualOldNativeA0PhysicalSignedPathHomogeneous432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs
      w η hη hηw hwU k (by omega) r z p a b hrk
    have hEq:(Real.exp (2*w)*actualOldNativeA0UniformConstant432 J step.J κmin w*
        ((2+Real.exp 1)*(6+2*Real.pi))^k*(∑'q:ℤ,actualHistIntegerWeight432 q)^4/
        (step.L:ℝ)^(k+1)*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))*(p.length:ℝ)^k=
        C*Q^k*((p.length:ℝ)/(step.L:ℝ))^k:=by
      dsimp [C,Q]
      rw [pow_add,div_pow]
      field_simp [hLr.ne']
    rw [hEq] at hh
    refine hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (mul_nonneg hC (pow_nonneg hQ _)))
    dsimp [D]
    apply div_le_div_of_nonneg_right _ hLr.le
    linarith [show 0≤(p.length:ℝ) by positivity]
  rw [←actualOldSignedPathPoint432]
  have hh:=actualOldFarTaylorRemainder432 actualOldSignedStepLift432 p P K r D
    (C*Real.exp (w*D)) (fun k=>C*Q^k) hD (mul_nonneg hC (Real.exp_pos _).le)
    (fun k=>mul_nonneg hC (pow_nonneg hQ _)) hkern hPoly
  refine hh.trans_eq ?_
  rw [←Finset.mul_sum]
  ring

theorem actualOldNativeTPhysicalQuarterFarTaylor432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (w η:ℝ)(hη:0<η)(hηw:η<w)(hwU:w≤actualOldNativeTUniformWidth432 J step.J κmin)
    (P:ℕ)(hP:P+2≤step.J)(r z:LiftVector)(p:List Step)(a b:HistTwo)
    (hr:∀j,|(r j:ℝ)|+(P:ℝ)≤(step.L:ℝ)/2)
    (hFar:(step.L:ℝ)/4≤(p.length:ℝ)):
    let S:=actualOldDiagonalHistory432 steps
    let F:=fun rr=>actualOrdinaryCellSymbol step.L (fun l q=>actualRegularTAlias S step (fun i=>(q i:ℂ)) l) rr
    let K:=fun rr=>actualPhysicalFourierCoefficient (F rr) z a b
    let C:=Real.exp (2*w)*actualOldNativeTUniformConstant432 J step.J κmin w*
          (∑'q:ℤ,actualHistIntegerWeight432 q)^4/(step.L:ℝ)^2*
          Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ))
    let Q:ℝ:=(2+Real.exp 1)*(6+2*Real.pi)
    let D:ℝ:=4*(p.length:ℝ)/(step.L:ℝ)
    |K (r+signedNet p)-actualOldPathTaylorPoly432 actualOldSignedStepLift432 p P K r|≤
      C*(Real.exp (w*D)+(∑k∈Finset.range P,Q^k))*D^P:=by
  intro S F K C Q D
  have hLr:0<(step.L:ℝ):=by exact_mod_cast step.hL
  have hw:0<w:=hη.trans hηw
  have hC0:=actualOldNativeTUniformConstantNonnegative432 J step.J κmin w hmin
  have hC:0≤C:=by unfold C;positivity
  have hQ:0≤Q:=by unfold Q;positivity
  have hD:1≤D:=(le_div_iff₀ hLr).2 (by linarith)
  have hkern:|K (actualOldPathPoint432 actualOldSignedStepLift432 r p)|≤C*Real.exp (w*D):=by
    rw [actualOldSignedPathPoint432]
    have hh:=actualOldNativeTGlobalPhysicalFourier432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs
      w η hη hηw hwU (r+signedNet p) z a b
    have hp:=actualOldFarPathPhasePrice432 p r (step.L:ℝ) w hLr hw.le (fun j=>(le_add_of_nonneg_right (by positivity)).trans (hr j))
    refine hh.trans ?_
    have h:=mul_le_mul_of_nonneg_right hp
      (show 0≤actualOldNativeTUniformConstant432 J step.J κmin w*
        (∑'q:ℤ,actualHistIntegerWeight432 q)^4/(step.L:ℝ)^2*
        Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)) by positivity)
    convert h using 1 <;> dsimp [C,D] <;> (try rw [show w*(4*(p.length:ℝ)/(step.L:ℝ))=4*w*(p.length:ℝ)/(step.L:ℝ) by ring]) <;> ring
  have hPoly:∀k<P,|actualOldPathHomogeneous432 actualOldSignedStepLift432 p k K r|≤C*Q^k*D^k:=by
    intro k hk
    have hrk:∀j,|(r j:ℝ)|+(k:ℝ)≤(step.L:ℝ)/2:=fun j=>
      (add_le_add le_rfl (by exact_mod_cast Nat.le_of_lt hk)).trans (hr j)
    have hh:=actualOldNativeTPhysicalSignedPathHomogeneous432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs
      w η hη hηw hwU k (by omega) r z p a b hrk
    have hEq:(Real.exp (2*w)*actualOldNativeTUniformConstant432 J step.J κmin w*
        ((2+Real.exp 1)*(6+2*Real.pi))^k*(∑'q:ℤ,actualHistIntegerWeight432 q)^4/
        (step.L:ℝ)^(k+2)*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))*(p.length:ℝ)^k=
        C*Q^k*((p.length:ℝ)/(step.L:ℝ))^k:=by
      dsimp [C,Q]
      rw [pow_add,div_pow]
      field_simp [hLr.ne']
    rw [hEq] at hh
    refine hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (mul_nonneg hC (pow_nonneg hQ _)))
    dsimp [D]
    apply div_le_div_of_nonneg_right _ hLr.le
    linarith [show 0≤(p.length:ℝ) by positivity]
  rw [←actualOldSignedPathPoint432]
  have hh:=actualOldFarTaylorRemainder432 actualOldSignedStepLift432 p P K r D
    (C*Real.exp (w*D)) (fun k=>C*Q^k) hD (mul_nonneg hC (Real.exp_pos _).le)
    (fun k=>mul_nonneg hC (pow_nonneg hQ _)) hkern hPoly
  refine hh.trans_eq ?_
  rw [←Finset.mul_sum]
  ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeA0PhysicalQuarterFarTaylor432
#print axioms Step17Source.Occupied.Marked.actualOldNativeTPhysicalQuarterFarTaylor432
