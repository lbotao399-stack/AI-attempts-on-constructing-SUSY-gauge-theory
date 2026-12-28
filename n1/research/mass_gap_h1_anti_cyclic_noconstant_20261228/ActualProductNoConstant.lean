import XuGap.ActualProductExcludes
import XuGap.ActualMovingCore
noncomputable section
open MeasureTheory Real Filter Topology
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (D:Module.End ℂ S.resolution.smooth)
 (hLocal:∀ A∈X.fields.fields Set.univ,∀ x:Momentum,∀ᶠ n:ℕ in atTop,
    Commute (S.shiftCore (spaceRay n+x) D) A.act)
 (F:PointForm S.resolution.pieces)
 (hF:∀ x u v,F.read x u v=⟪(u:H),(S.shiftCore x D v:H)⟫_ℂ)
 (h0:⟪(X.fields.vacuum:H),(D X.fields.vacuum:H)⟫_ℂ=0)
 {E:ℝ} (he:0<E) (Y:H→L[ℂ] H)
 (hY:∀ v:H,Y v=S.cut E (D (X.energy.core he.le v)))
include hLocal hF h0 hY in
theorem actualOriginalProduct_noConstant (g:𝓢(Momentum,ℂ)) (τ:ℝ) (_hτ:0<τ) (u v:H):
    ExcludesConstant (fun x=>⟪u,shellRead g τ (fun y=>S.moving Y E 1 (x+y)) v⟫_ℂ):=by
  have hmat (x:Momentum):⟪u,S.moving Y E 1 x v⟫_ℂ=
      F.read x (X.energy.core he.le u) (X.energy.core he.le v):=by
    rw [hF,actualMoving_core S X.fields.susy X.energy he D Y hY]
    rw [one_smul,←(S.cut_band E).hermitian]
    rfl
  simp_rw [shellRead_element (S.moving_regular Y he.le 1),hmat]
  exact actualOriginalProduct_excludes X D hLocal F hF h0 (inverseKernel g) τ
    (X.energy.core he.le u) (X.energy.core he.le v)

#print axioms XuGap.actualOriginalProduct_noConstant
end XuGap
