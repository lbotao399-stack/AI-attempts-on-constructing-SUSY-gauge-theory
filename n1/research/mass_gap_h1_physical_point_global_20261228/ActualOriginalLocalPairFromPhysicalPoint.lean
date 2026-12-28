import XuGap.ActualOriginalLocalPairExact
import XuGap.ActualRawEq13SpinVariation
import XuGap.ActualWardLocalityScaledRoster
import XuGap.ActualStrictVacuumScaledReal
import XuGap.ActualPhysicalPointFieldGrowth
import XuGap.ActualPointGrowthScaledPadded
noncomputable section
open Filter Topology MeasureTheory Set Metric
open scoped InnerProductSpace ComplexConjugate SchwartzMap
namespace XuGap
variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
namespace ActualUltraPreHilbert
variable (U:Ultrafilter ℕ) (hU:(U:Filter ℕ)≤atTop)
variable (e:ℕ→ℝ) (he:∀ n,0<e n) (he1:∀ n,e n≤1) (he0:Tendsto e atTop (𝓝 0))
variable (i:ι) (f g:SpaceTest) (hf:HasCompactSupport (⇑f:Momentum→ℂ)) (hg:HasCompactSupport (⇑g:Momentum→ℂ))
variable (hfg:∀ x:Momentum,g x=star (f x))
variable (hRf:tsupport f⊆closedBall 0 4) (hRg:tsupport g⊆closedBall 0 4)
variable (w:WardLocality X.fields)
include hU he1 he0 hf hg hfg hRf hRg w in
theorem actualOriginalLocalPair_fromPhysicalPoint {a:ℝ} (ha:0≤a) (p:ℕ) (hp:a≤p)
    {C K:ℝ} (hC:0≤C) (hK:0≤K)
    (hF:∀ E:ℝ,0<E→E≤1/8→‖physicalPoint (X.fields.form i) E 0‖≤C*E^a)
    (hG:∀ E:ℝ,0<E→E≤1/8→‖physicalPoint (X.fields.form (X.fields.conjugate i)) E 0‖≤K*E^a)
    (hStrict:Tendsto (fun E:ℝ=>‖physicalPoint (X.fields.form (X.fields.conjugate i)) E 0 X.fields.vacuum‖/E^a)
      (𝓝[>] 0) (𝓝 0))
    (r:ℝ) (hr:0<r) :
    let A:ℕ→ℂ:=fun n=>↑((e n)^(-a))
    ∃ L:OriginalLocalPair S e (fun n=>(he n).le),
      L.F=actualScaledReadF X e i f A ∧ L.G=actualScaledReadG X e i g A ∧
      L.sourceAverage U S e (fun n=>(he n).le) (fun x=>(actualPositiveWeight x).re) r := by
  let A:ℕ→ℂ:=fun n=>↑((e n)^(-a))
  let F:=actualScaledReadF X e i f A
  let G:=actualScaledReadG X e i g A
  have hA (n:ℕ):star (A n)=A n:=by unfold A; simp
  obtain ⟨B,wF⟩:=actualFieldGrowth_fromSmall (X.fields.form i) a ha hC hF
  obtain ⟨D,wG⟩:=actualFieldGrowth_fromSmall (X.fields.form (X.fields.conjugate i)) a ha hK hG
  let dF:=p+fieldDegree (X.fields.form i)
  let dG:=p+fieldDegree (X.fields.form (X.fields.conjugate i))
  have hBF:=actualPointGrowth_scaledPadded (X.fields.form i) e he he1 hp wF
  have hBG:=actualPointGrowth_scaledPadded (X.fields.form (X.fields.conjugate i)) e he he1 hp wG
  have hB0:=wF.constant
  have hD0:=wG.constant
  have hRawF : ActualRawEq13 S e F dF :=
    actualPointGrowth_rawEq13 X e he i A f hf dF (by positivity) hBF
  have hRawG : ActualRawEq13 S e G dG := by
    have h:=actualPointGrowth_rawEq13 X e he (X.fields.conjugate i) A g hg dG (by positivity) hBG
    have hEq : G=actualScaledReadF X e (X.fields.conjugate i) g A := by
      funext n
      change star (A n) • _ = A n • _
      rw [hA]
    rw [hEq]
    exact h
  let HF:=actualOriginalRowModel_fromRawEq13 S e he F dF hRawF
  let HG:=actualOriginalRowModel_fromRawEq13 S e he G dG hRawG
  let HFV (z:ℂ):=actualOriginalRowModel_fromRawEq13 S e he
    (actualOriginalScaledVariation S (fun n=>(e n)⁻¹) (X.fields.susy.spin z) (X.fields.parity i) F) (dF+1)
    (actualRawEq13_spinVariation X e he F dF hRawF z (X.fields.parity i))
  let HGV (z:ℂ):=actualOriginalRowModel_fromRawEq13 S e he
    (actualOriginalScaledVariation S (fun n=>(e n)⁻¹) (X.fields.susy.spin z) (X.fields.parity i) G) (dG+1)
    (actualRawEq13_spinVariation X e he G dG hRawG z (X.fields.parity i))
  have hFG:=actualScaledRead_formal X e he i f g hf hg hfg A
  have hRoster (n:ℕ):ActualOriginalLocalRoster X (F n) (G n) (X.fields.parity i) (e n)⁻¹ :=
    actualScaledOriginalLocalRoster X i f g hf hg hRf hRg (e n) (he n) (A n) (star (A n))
      (actualWardLocality_scaledRoster X.fields w e n)
  have hPoint (m:ℕ):
      Tendsto (fun n=>‖star (A n) • physicalPoint (X.fields.form (X.fields.conjugate i)) (e n*m) 0 X.fields.vacuum‖)
        atTop (𝓝 0) := by
    simp only [hA]
    exact actualStrictVacuum_scaledReal (X.fields.form (X.fields.conjugate i)) X.fields.vacuum X.ground e he he0 a hStrict m
  obtain ⟨LL,hLLF,hLLG,_,_,h⟩:=actualOriginalLocalPair_fromEq15_exact U hU S X e he F G HF HG hFG (X.fields.parity i)
    HFV HGV hRoster (X.fields.conjugate i) g hg (fun n=>star (A n)) (fun _=>rfl) hPoint
    (actualOriginalSquare_graph_fromRows S X e he F G HG hFG) r hr
  exact ⟨LL,hLLF,hLLG,h⟩

#print axioms XuGap.ActualUltraPreHilbert.actualOriginalLocalPair_fromPhysicalPoint
end ActualUltraPreHilbert
end XuGap
