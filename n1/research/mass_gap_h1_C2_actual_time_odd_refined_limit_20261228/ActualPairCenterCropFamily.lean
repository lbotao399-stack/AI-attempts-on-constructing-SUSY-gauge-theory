import XuGap.ActualPairUniformFamily
import XuGap.ActualPairWardRemote
import XuGap.ActualUniformWardBox
import XuGap.ActualTransversePairNoConstant
noncomputable section
open Set MeasureTheory Real Filter Topology Metric
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (A B:ℕ→Module.End ℂ S.resolution.smooth)
 (hAdj:∀ n:ℕ,∀ u v:S.resolution.smooth,⟪(A n u:H),(v:H)⟫_ℂ=⟪(u:H),(B n v:H)⟫_ℂ)
 (hA:ActualUniformSeminormRegular S A) (hB:ActualUniformSeminormRegular S B)
 {r:ℝ}
 (hWardA:∀ n:ℕ,∀ z:ℂ,A n∈actualLocalVariationalOdd X (X.fields.susy.spin z) true (closedBall (0:Momentum) r)∧
    A n∈actualLocalVariationalOdd X ((X.fields.susy.spin z)*(X.fields.susy.spin z)) false (closedBall (0:Momentum) r))
 (hWardB:∀ n:ℕ,∀ z:ℂ,B n∈actualLocalVariationalOdd X (X.fields.susy.spin z) true (closedBall (0:Momentum) r)∧
    B n∈actualLocalVariationalOdd X ((X.fields.susy.spin z)*(X.fields.susy.spin z)) false (closedBall (0:Momentum) r))
 {E:ℝ} (he:0<E) (R:ℝ)
include hAdj hA hB hWardA hWardB in
theorem actualOriginalPair_centerCrop_family :
    ∃ C:ℝ,0≤C∧∀ a b c f {δ:ℝ},0<δ→b-a≤δ→f-c≤δ→
      ∀ n:ℕ,∀ d:Spatial,‖d‖≤R→
      ∃ Z:H→L[ℂ] H,
        (∀ v:H,Z v=S.cut E (actualCenteredCore X (actualSpatialPair (S:=S) (A n) (B n) 0 d) (X.energy.core he.le v):H))∧
        ‖S.read (actualTransverseCropSymbol E he.le a b c f)*Z*
          S.read (actualTransverseCropSymbol E he.le a b c f)‖≤C*√δ:=by
  let α:Type:= ℕ×{d:Spatial//‖d‖≤R}×Bool
  let D (p:α):Module.End ℂ S.resolution.smooth:=actualCenteredPairComponent X (A p.1) (B p.1) p.2.1.val p.2.2
  obtain ⟨hRegR,hRegI⟩:=actualPairCentered_familyUniform X (A∘fun p:α=>p.1) (B∘fun p:α=>p.1)
    (hA.comp (fun p:α=>p.1)) (hB.comp (fun p:α=>p.1)) (fun p:α=>p.2.1.val)
  have hD:ActualUniformSeminormRegular S D:=by
    intro m
    obtain ⟨n,C,hC,h⟩:=hRegR m
    obtain ⟨k,K,hK,h'⟩:=hRegI m
    refine ⟨max n k,C+K,by positivity,fun p v=>?_⟩
    rcases p with ⟨i,d,b⟩
    cases b
    · change S.resolution.pieces.p m (actualCenteredCore X (actualPairReal (S:=S) (A i) (B i) d.val) v)≤_
      exact (h (i,d,false) v).trans (mul_le_mul (le_add_of_nonneg_right hK) (S.resolution.pieces.mono (le_max_left _ _) v) (apply_nonneg _ _) (by positivity))
    · change S.resolution.pieces.p m (actualCenteredCore X (actualPairImag (S:=S) (A i) (B i) d.val) v)≤_
      exact (h' (i,d,true) v).trans (mul_le_mul (le_add_of_nonneg_left hC) (S.resolution.pieces.mono (le_max_right _ _) v) (apply_nonneg _ _) (by positivity))
  have hSym (p:α):(D p).IsSymmetric:=by
    rcases p with ⟨i,d,b⟩
    cases b
    · exact actualCenteredCore_symm X _ (actualPairReal_symmetric (A i) (B i) (hAdj i) d.val)
    · exact actualCenteredCore_symm X _ (actualPairImag_symmetric (A i) (B i) (hAdj i) d.val)
  have hLoc (p:α) (z:ℂ) (x:Momentum) (y w:Spatial) (hsep:6*(r+R)<‖w-y‖):
      Commute (oddDiff (X.fields.susy.spin z) (S.shiftCore (x+spaceVector y) (D p)))
        (S.shiftCore (x+spaceVector w) (D p))∧
      Commute (oddDiff ((X.fields.susy.spin z)*(X.fields.susy.spin z)) (S.shiftCore (x+spaceVector y) (D p)))
        (S.shiftCore (x+spaceVector w) (D p)):=by
    let Q:=X.fields.susy.spin z
    have hQ:∀ x v,Q (S.translate x v)=S.translate x (Q v):=fun x v=>X.shift_spin x z v
    have hQ2:∀ x v,(Q*Q) (S.translate x v)=S.translate x ((Q*Q) v):=by intro x v;rw [Module.End.mul_apply,hQ,hQ];rfl
    exact ⟨actualPairWard_remote X (A p.1) (B p.1) Q true hQ (hWardA p.1 z).1 (hWardB p.1 z).1 p.2.1.val p.2.1.property p.2.2 x y w hsep,
      actualPairWard_remote X (A p.1) (B p.1) (Q*Q) false hQ2 (hWardA p.1 z).2 (hWardB p.1 z).2 p.2.1.val p.2.1.property p.2.2 x y w hsep⟩
  obtain ⟨K,hK,hWard⟩:=actualUniformWard_box X he D hD (6*(r+R)) hSym hLoc
  obtain ⟨C,hC,hBound⟩:=actualTransverse_uniform_pairNoConstant X he K hK
  refine ⟨C,hC,fun a b c f δ hd hab hcf n d hdR=>?_⟩
  let pR:α:=(n,⟨d,hdR⟩,false)
  let pI:α:=(n,⟨d,hdR⟩,true)
  have hFar (p:α) (W:CoreField S.resolution.smooth) (hW:W∈X.fields.fields univ) (x:Momentum):
      ∀ᶠ n:ℕ in atTop,Commute (S.shiftCore (spaceRay n+x) (D p)) W.act:=by
    obtain ⟨hr,hi⟩:=actualLocalRow_centerPair_far X (isCompact_closedBall (0:Momentum) r) (A p.1) (B p.1)
      (hWardA p.1 0).1.1 (hWardB p.1 0).1.1 p.2.1.val W hW x
    rcases p with ⟨i,d,b⟩
    cases b <;> assumption
  have hz (p:α):⟪(X.fields.vacuum:H),(D p X.fields.vacuum:H)⟫_ℂ=0:=by
    rcases p with ⟨i,d,b⟩
    cases b <;> exact actualCenteredCore_vacuum X _
  obtain ⟨ZR,hYR,hNR⟩:=actualCoreCompression_noConstant X (D pR) (hFar pR)
    (ActualUniformSeminormRegular.each S hD pR) (hz pR) he
  obtain ⟨ZI,hYI,hNI⟩:=actualCoreCompression_noConstant X (D pI) (hFar pI)
    (ActualUniformSeminormRegular.each S hD pI) (hz pI) he
  refine ⟨ZR+Complex.I • ZI,fun v=>?_,hBound a b c f hd hab hcf ZR ZI hNR hNI ?_⟩
  · rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,hYR,hYI,actualPair_centered_split]
    simp only [LinearMap.add_apply,LinearMap.smul_apply,Submodule.coe_add,Submodule.coe_smul_of_tower,map_add,map_smul]
    rfl
  · intro Z hZ
    rcases hZ with hZ|hZ
    · rw [hZ];exact hWard pR ZR hYR
    · rw [hZ];exact hWard pI ZI hYI
#print axioms XuGap.actualOriginalPair_centerCrop_family
end XuGap
