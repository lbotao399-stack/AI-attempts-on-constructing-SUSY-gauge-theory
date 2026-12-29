import XuGap.ActualPresectorChargeCut
noncomputable section
open scoped InnerProductSpace
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S:JointSpectrum H) (G:Superalgebra S.resolution.smooth)
  (r:EnergyCut (G.P 0) S.cut)
theorem actualPresectorMomentum_fixed (j:Fin 4) (c:ℝ) (x:H):
    S.cut c (S.read (momentumSymbol j c) x)=S.read (momentumSymbol j c) x:=by
  rw [←ContinuousLinearMap.mul_apply]
  change (S.read (energySymbol c)*S.read (momentumSymbol j c)) x=_
  rw [←S.mul (energySymbol_bounded _) (momentum_bounded _ _)]
  congr 1
  congr 1
  funext p
  by_cases hp:p.1≤c <;> simp [momentumSymbol,energySymbol,hp]
theorem actualPresectorQ_momentum (j:Fin 4) (i:Fin 2)
    (hGen:IsTranslationGenerator S j (G.P j)) {c:ℝ} (hc:0≤c):
    Commute (G.cutQ r hc i) (S.read (momentumSymbol j c)):=by
  apply ContinuousLinearMap.ext
  intro x
  change (G.Q i (r.core hc (S.read (momentumSymbol j c) x)):H)=
    S.read (momentumSymbol j c) (G.Q i (r.core hc x):H)
  rw [←actualPresectorGenerator_cut_action S G r j hGen c hc x,
    ←actualPresectorGenerator_cut_action S G r j hGen c hc (G.Q i (r.core hc x):H)]
  have h₁:r.core hc (G.P j (r.core hc x):H)=G.P j (r.core hc x):=by
    apply Subtype.ext
    change S.cut c (G.P j (r.core hc x):H)=_
    rw [actualPresectorGenerator_cut_action S G r j hGen c hc x,actualPresectorMomentum_fixed]
  have h₂:r.core hc (G.Q i (r.core hc x):H)=G.Q i (r.core hc x):=
    Subtype.ext ((G.preserve r hc (r.core_fixed hc x) i).1)
  rw [h₁,h₂]
  exact congrArg (fun A:Module.End ℂ S.resolution.smooth=>(A (r.core hc x):H))
    (G.commQ j i).eq.symm
theorem actualPresectorBar_momentum (j:Fin 4) (i:Fin 2)
    (hGen:IsTranslationGenerator S j (G.P j)) {c:ℝ} (hc:0≤c):
    Commute (G.cutBar r hc i) (S.read (momentumSymbol j c)):=by
  apply ContinuousLinearMap.ext
  intro x
  change (G.bar i (r.core hc (S.read (momentumSymbol j c) x)):H)=
    S.read (momentumSymbol j c) (G.bar i (r.core hc x):H)
  rw [←actualPresectorGenerator_cut_action S G r j hGen c hc x,
    ←actualPresectorGenerator_cut_action S G r j hGen c hc (G.bar i (r.core hc x):H)]
  have h₁:r.core hc (G.P j (r.core hc x):H)=G.P j (r.core hc x):=by
    apply Subtype.ext
    change S.cut c (G.P j (r.core hc x):H)=_
    rw [actualPresectorGenerator_cut_action S G r j hGen c hc x,actualPresectorMomentum_fixed]
  have h₂:r.core hc (G.bar i (r.core hc x):H)=G.bar i (r.core hc x):=
    Subtype.ext ((G.preserve r hc (r.core_fixed hc x) i).2)
  rw [h₁,h₂]
  exact congrArg (fun A:Module.End ℂ S.resolution.smooth=>(A (r.core hc x):H))
    (G.commBar j i).eq.symm
#print axioms XuGap.actualPresectorMomentum_fixed
#print axioms XuGap.actualPresectorQ_momentum
#print axioms XuGap.actualPresectorBar_momentum
end XuGap
