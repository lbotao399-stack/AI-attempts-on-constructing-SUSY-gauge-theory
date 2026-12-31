import OriginalActualFullSelectedGuardedChartMagnitudeReserve851

/-! Actual live-factor decomposition of the FULL literal selected
payload: no protector is inferred from the seed bank alone. The
original actual profile/test, Wick scalar and rare branches must
really be nonzero. Source only. -/
namespace XuGap.ActualGeneratedComponentIntegrated851
open NativeSchwartz ActualGeneratedOwnerData851 ActualGeneratedOwnerModulus851 ActualGeneratedMandatorySplit851
 ActualSeedOwnerCardinality851 ActualInnerUnionReserve851
open scoped BigOperators
noncomputable section
variable {Y Seed F B C K A H Fr De Tag Pr γ ι κ χ Out SK:Type}
 [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
 [Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C]
 [Fintype γ][Fintype ι][DecidableEq ι][Fintype κ][Fintype χ][LinearOrder Out][Fintype SK]
variable {n:ℕ}{O:Fin n→Type}[∀i,Fintype (O i)]{PT:(i:Fin n)→SK→Type}[∀i j,Fintype (PT i j)]
variable (G:ActualOwnerGeometry (Y:=Y) (Seed:=Seed) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H) (Fr:=Fr) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (V:ActualOwnerValues (Z:=ι→ℝ) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (W:ActualWickValues (Z:=ι→ℝ) (Out:=Out) (O:=O) (PT:=PT))
variable (β:ℂ)(ratio:γ→(ι→ℝ)→ℂ)(score:(ι→ℝ)→ℂ)
    (e:κ×χ↪ι)(R:ℝ)(z:ι→ℝ)
variable (live:actualSelectedPayloadLive G V W β ratio score e R z)

theorem actualFullLiveMandatory:actualMandatoryLive G V β z:=by
  classical
  intro hz
  unfold actualMandatoryLive at hz
  apply live
  unfold actualGeneratedSelectedPayload originalFullSelectedActualPayload851
  rw [hz]
  simp

theorem actualFullLiveMandatoryFactor
    (l:PhysicalMandatory (F:=F) (B:=B) (C:=C) (K0:=K) (De:=De) (Tag:=Tag) (Pr:=Pr) G.selected)
    (hl:l∈originalFullMandatoryAll851 G.sites G.r G.kind G.anchors):
    actualMandatoryValue G V β l z≠0:=by
  classical
  intro hz
  have hm:=actualFullLiveMandatory G V W β ratio score e R z live
  apply hm
  unfold actualMandatoryLive
  rw [Finset.prod_eq_zero hl hz,zero_mul]

theorem actualFullLiveFrozenFactor (l:Fr)(hl:l∈G.frozen):
    actualFrozenValue V l z≠0:=by
  classical
  intro hz
  have hm:=actualFullLiveMandatory G V W β ratio score e R z live
  apply hm
  unfold actualMandatoryLive
  rw [Finset.prod_eq_zero hl hz,mul_zero]

theorem actualFullLiveRatioFactor (g:γ):ratio g z≠0:=by
  classical
  intro hz
  apply live
  unfold actualGeneratedSelectedPayload originalFullSelectedActualPayload851
  rw [Finset.prod_eq_zero (Finset.mem_univ g) hz]
  simp

theorem actualFullLiveScore:score z≠0:=by
  classical
  intro hz
  apply live
  unfold actualGeneratedSelectedPayload originalFullSelectedActualPayload851
  rw [hz]
  simp

theorem actualFullLiveWick:
    actualClippedWickValue W (fun z=>∀j:κ,R^2≤∑c:χ,(z (e (j,c)))^2) z≠0:=by
  classical
  intro hz
  apply live
  unfold actualGeneratedSelectedPayload originalFullSelectedActualPayload851
  rw [hz]
  simp

theorem actualFullLiveRare:∀j:κ,R^2≤∑c:χ,(z (e (j,c)))^2:=by
  classical
  by_contra hn
  have hw:=actualFullLiveWick G V W β ratio score e R z live
  apply hw
  simp [actualClippedWickValue,hn]

theorem actualFullLiveScalar:W.scalar z≠0:=by
  classical
  intro hz
  have hw:=actualFullLiveWick G V W β ratio score e R z live
  apply hw
  simp [actualClippedWickValue,hz]

end
end XuGap.ActualGeneratedComponentIntegrated851
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualFullLiveMandatory
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualFullLiveMandatoryFactor
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualFullLiveFrozenFactor
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualFullLiveRatioFactor
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualFullLiveScore
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualFullLiveWick
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualFullLiveRare
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualFullLiveScalar
