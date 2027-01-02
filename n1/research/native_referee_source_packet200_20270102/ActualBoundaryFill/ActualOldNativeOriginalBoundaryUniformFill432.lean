import ActualOldNativeOriginalBoundaryRectBins432

namespace XuGap.ActualRepairRectCuts432
open ActualNativeFaceSelectorBall851 ActualRepairInstructionOrbit851
 ActualRepairCompactAngle851 ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851 ActualNativeQuaternionChord851 ActualRepairPathCompatibility851
noncomputable section

/-- The fixed puncture and filling constants depend on the actual
lower-rank ratio price K and fixed aspect κ, not on C0 or period. -/
theorem actualBoundaryUniformRectangleFill432 (K κ:ℝ)(hK:0≤K)(hκ:0≤κ):
    ∃D:ℝ,1≤D∧∀(P:Rect)(C0:ℕ),0<C0→dim P≤3→
    (∀j∈active P,(C0:ℤ)≤P.hi j-P.lo j)→
    (∀j∈active P,(actualBoundaryWidth432 P j:ℝ)≤4*κ*C0)→
    ∀(mesh:Finset Index),(mesh.Nonempty)→
    (∀x∈mesh,actualBoundaryVertex432 P x)→∀ratio:Index→SU2,
    (∀i b x y,actualBoundaryFaceVertex432 P i b x→actualBoundaryFaceVertex432 P i b y→
      actualIntegerL1Nat432 x y=1→chord (ratio x*(ratio y)⁻¹)≤K/C0)→
    ∃g:Index→SU2,(∀x∈mesh,g x=ratio x)∧
      ∀x y,chord (g x*(g y)⁻¹)≤D/(C0:ℝ)*actualBoundaryL1432 x y:=by
  let A0:=max K 2
  have hA0:0≤A0:=le_trans (by norm_num) (le_max_right K 2)
  obtain ⟨C,hC⟩:=exists_nat_gt (max 1 (1024*A0*κ))
  let M:ℕ:=6*(C+1)^2+1
  have hM:6*(C+1)^2<M:=by dsimp [M];omega
  have hM0:0<M:=by omega
  have hC0:0<C:=by have hh:=lt_of_le_of_lt (le_max_left _ _) hC; exact_mod_cast (lt_trans (by norm_num : (0:ℝ)<1) hh)
  have hBig:1024*A0*κ≤C:=(le_max_right _ _).trans hC.le
  let ε:ℝ:=1/(16*(M:ℝ))
  have hε:0<ε:=by dsimp [ε]; positivity
  have hε1:ε≤1:=by
    dsimp [ε]
    apply (div_le_one (by positivity)).mpr
    have hh:(1:ℝ)≤M:=by exact_mod_cast hM0
    linarith
  let D:=max 1 (4*(90/ε^4)*A0)
  refine ⟨D,le_max_left _ _,?_⟩
  intro P C0 hC0' hdim hw hw' mesh hm hmesh ratio hEdge
  have hA:0≤A0/(C0:ℝ):=div_nonneg hA0 (by positivity)
  have hLip:∀x∈mesh,∀y∈mesh,chord (ratio x*(ratio y)⁻¹)≤A0/(C0:ℝ)*actualBoundaryL1432 x y:=by
    intro x hx y hy
    exact actualBoundaryRatioLipschitz432 P ratio C0 hC0' hw K hK hEdge x y (hmesh x hx) (hmesh y hy)
  have hC0R:(0:ℝ)<C0:=by exact_mod_cast hC0'
  obtain ⟨hSmall,hCount⟩:=actualBoundaryFixedBinMargins432 C M A0 κ C0 hC0 hM hA0 hκ hC0R hBig
  obtain ⟨p,hp⟩:=actualBoundaryRectangleHole432 P mesh hmesh ratio (A0/C0) (4*κ*C0)
    hA (by positivity) hw' hLip M (C*M) hM0 (Nat.mul_pos hC0 hM0) hdim hSmall hCount
  have hHole:∀x∈mesh,ε≤chord (ratio x*p⁻¹):=by
    intro x hx
    have hh:=hp x hx
    have he:(ratio x*p⁻¹)⁻¹=p*(ratio x)⁻¹:=by group
    rwa [←he,chordInv] at hh
  obtain ⟨g,hg,hbound⟩:=actualBoundaryFiniteMeshFill432 mesh hm ratio p ε (A0/C0) hε hε1 hA hHole hLip
  refine ⟨g,hg,?_⟩
  intro x y
  apply (hbound x y).trans
  have hh:4*(90/ε^4)*(A0/(C0:ℝ))≤D/(C0:ℝ):=by
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_max_right _ _) hC0R.le
  exact mul_le_mul_of_nonneg_right hh (actualBoundaryL1Nonneg432 x y)

#print axioms actualBoundaryUniformRectangleFill432
end
end XuGap.ActualRepairRectCuts432
