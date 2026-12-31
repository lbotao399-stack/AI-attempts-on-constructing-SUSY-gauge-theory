import ActualOldLocalSelectedOwnerUnion432
import ActualOldReverseHeldTaggedMandatoryMeasurable432

/-! Corrected direct local Γ scalar weight on literal GLOBAL
owner indices selected by the true component. The original
global A/selector/rows and Used Q remain unchanged; no
empty seed trick or recomputed local numerical window. -/
namespace XuGap.ActualGeneratedComponentIntegrated851
open ActualGeneratedOwnerData851 ActualGeneratedOwnerModulus851 NativeSchwartz
  ActualSelectedEnergyRoster851 ActualSeedOwnerCardinality851
  ActualInnerUnionReserve851 MeasureTheory
open Step17Source.Occupied.HardTwo
open scoped BigOperators ENNReal Matrix
noncomputable section
variable {Y Seed F B C K A H Fr De Tag Pr γ ι κ χ:Type}
 [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
 [Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C][DecidableEq Fr]
 [Fintype γ][Fintype ι][DecidableEq ι][Fintype κ][Fintype χ]
variable (G:ActualOwnerGeometry (Y:=Y)(Seed:=Seed)(F:=F)(B:=B)(C:=C)(K:=K)
  (A:=A)(H:=H)(Fr:=Fr)(De:=De)(Tag:=Tag)(Pr:=Pr))
variable (V:ActualOwnerValues (Z:=ι→ℝ)(F:=F)(B:=B)(C:=C)(K:=K)
  (A:=A)(H:=H)(De:=De)(Tag:=Tag)(Pr:=Pr))
local instance : DecidableEq (originalFullSeedComponent851 G.sites G.r):=Classical.decEq _
variable (O:Finset (originalFullSeedComponent851 G.sites G.r))

def actualOldReverseSelectedOwnerFactor432(β:ℂ)
    (owner:originalFullSeedComponent851 G.sites G.r)(z:ι→ℝ):ℂ:=
  (∏l∈originalFullMandatoryQueries851 G.sites G.r G.kind G.anchors owner,actualMandatoryValue G V β l z)*
  (∏l∈originalFullFrozenFor851 G.sites G.r G.frozen G.fsite owner,actualFrozenValue V l z)

def actualOldReverseLocalOwnerScalarWeight432
    (β:ℂ)(ratio:γ→(ι→ℝ)→ℂ)(base score:(ι→ℝ)→ℂ)(z:ι→ℝ):ℂ:=
  ((∏owner∈O,actualOldReverseSelectedOwnerFactor432 G V β owner z)*
    (∏g,ratio g z))*base z*score z

theorem actualOldReverseLocalOwnerScalarWeightUnion432
    (hr:0≤G.r)(hdiam:∀l x,x∈G.anchors l→∀y,y∈G.anchors l→dist x y≤8*G.r)
    (β:ℂ)(ratio:γ→(ι→ℝ)→ℂ)(base score:(ι→ℝ)→ℂ)(z:ι→ℝ):
    actualOldReverseLocalOwnerScalarWeight432 G V O β ratio base score z=
      originalFullSelectedActualPayload851 (actualOldLocalSelectedSites432 G.sites G.r O) G.r G.kind G.anchors
        (actualMandatoryValue G V β)
        (actualOldLocalSelectedFrozen432 G.sites G.r O G.frozen G.fsite)
        (actualFrozenValue V) ratio base score z:=by
  classical
  unfold actualOldReverseLocalOwnerScalarWeight432 actualOldReverseSelectedOwnerFactor432
    originalFullSelectedActualPayload851
  rw [actualOldLocalSelectedOwnerProduct432 G.sites G.r O hr G.kind G.anchors hdiam
    G.frozen G.fsite (fun l=>actualMandatoryValue G V β l z) (fun l=>actualFrozenValue V l z)]

theorem actualOldReverseLocalOwnerScalarEnvelope432
    (β:ℂ)(ratio:γ→(ι→ℝ)→ℂ)(base score:(ι→ℝ)→ℂ)
    (ownerPrice:originalFullSeedComponent851 G.sites G.r→ℝ)
    (F0:γ→(ι→ℝ)→ℝ)(P0:(ι→ℝ)→ℝ)(B0:ℝ)
    (hO0:∀o,0≤ownerPrice o)(hF0:∀g z,0≤F0 g z)(hP0:∀z,0≤P0 z)(hB0:0≤B0)
    (hO:∀o∈O,∀z,‖actualOldReverseSelectedOwnerFactor432 G V β o z‖≤ownerPrice o)
    (hratio:∀g z,‖ratio g z‖≤F0 g z)(hbase:∀z,‖base z‖≤B0)
    (hscore:∀z,‖score z‖≤P0 z)
    (e:κ×χ↪ι)(R:ℝ)
    (hrare:∀z,¬(∀j:κ,R^2≤∑a:χ,(z (e (j,a)))^2)→base z=0)(z:ι→ℝ):
    let B:=(∏o∈O,ownerPrice o)*B0
    ENNReal.ofReal ‖actualOldReverseLocalOwnerScalarWeight432 G V O β ratio base score z‖≤
      ENNReal.ofReal (B*(∏g,F0 g z)*P0 z)*
        ({z:ι→ℝ|∀j:κ,R^2≤∑a:χ,(z(e(j,a)))^2}.indicator (fun _=>1) z):=by
  classical
  intro B
  by_cases hz:∀j:κ,R^2≤∑a:χ,(z(e(j,a)))^2
  · have hown:‖∏o∈O,actualOldReverseSelectedOwnerFactor432 G V β o z‖≤∏o∈O,ownerPrice o:=by
      rw [norm_prod]
      exact Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun o ho=>hO o ho z)
    have hrat:‖∏g,ratio g z‖≤∏g,F0 g z:=by
      rw [norm_prod]
      exact Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun g _=>hratio g z)
    have hown0:0≤∏o∈O,ownerPrice o:=Finset.prod_nonneg fun _ _=>hO0 _
    have hrat0:0≤∏g,F0 g z:=Finset.prod_nonneg fun _ _=>hF0 _ _
    simp only [Set.indicator_of_mem hz,mul_one]
    apply ENNReal.ofReal_le_ofReal
    unfold actualOldReverseLocalOwnerScalarWeight432
    simp only [norm_mul]
    calc
      _≤(((∏o∈O,ownerPrice o)*(∏g,F0 g z))*B0)*P0 z:=by
        have hA:=mul_le_mul hown hrat (norm_nonneg _) hown0
        have hB:=mul_le_mul hA (hbase z) (norm_nonneg _) (mul_nonneg hown0 hrat0)
        exact mul_le_mul hB (hscore z) (norm_nonneg _) (mul_nonneg (mul_nonneg hown0 hrat0) hB0)
      _=B*(∏g,F0 g z)*P0 z:=by dsimp [B];ring
  · simp [actualOldReverseLocalOwnerScalarWeight432,hrare z hz]

end
end XuGap.ActualGeneratedComponentIntegrated851
