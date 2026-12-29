import XuGap.OriginalU11WordMapClosure851

/-! Canonical linear extension of a physical positive-time flux
from original word images with the exact graph seminorm bounds.
The map on S.resolution.smooth∞ is constructed, not assumed. -/
noncomputable section
open Filter Topology
namespace XuGap.NativeSchwartz
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (S:JointSpectrum H)
variable (W : Submodule ℂ S.resolution.smooth) (hW:OriginalWordGraphDense851 S W)
  (T : W →ₗ[ℂ] S.resolution.smooth) (hT:OriginalU11WordMapRegular851 S W T)

include hW hT in
theorem originalU11WordMap_canonicalExists851 (x:S.resolution.smooth):
    ∃ (y : S.resolution.smooth),
      (∀ u:ℕ→W,OriginalU11WordApprox851 S u x→
        Tendsto (fun n : ℕ => (T (u n):H)) atTop (𝓝 (y:H))) ∧
      ∀ m k:ℕ,∀ C:ℝ,0≤C→(∀ w:W,S.resolution.pieces.p m (T w)≤C*S.resolution.pieces.p k w.val)→
        S.resolution.pieces.p m y≤C*S.resolution.pieces.p k x:=by
  obtain ⟨u,hu⟩:=originalU11JointApprox851 S hW x
  obtain ⟨y,hy,hbound⟩:=originalU11WordMap_limit851 S W T hT hu
  refine ⟨y,fun v hv=>?_,hbound⟩
  have hd:=originalU11WordMap_Hdiff851 S W T hT hv hu
  rw [tendsto_iff_norm_sub_tendsto_zero] at hy ⊢
  refine squeeze_zero (g:=fun n=>‖(T (v n):H)-(T (u n):H)‖+‖(T (u n):H)-(y:H)‖)
    (fun _=>norm_nonneg _) (fun n=>?_) ?_
  · rw [show (T (v n):H)-(y:H)=((T (v n):H)-(T (u n):H))+((T (u n):H)-(y:H)) by abel]
    exact norm_add_le _ _
  simpa using hd.add hy

def originalU11WordMap_value851 (x:S.resolution.smooth):S.resolution.smooth :=
  (originalU11WordMap_canonicalExists851 S W hW T hT x).choose

theorem originalU11WordMap_value_spec851 (x:S.resolution.smooth):
    (∀ u:ℕ→W,OriginalU11WordApprox851 S u x→
      Tendsto (fun n : ℕ => (T (u n):H)) atTop (𝓝 (originalU11WordMap_value851 S W hW T hT x:H))) ∧
      ∀ m k:ℕ,∀ C:ℝ,0≤C→(∀ w:W,S.resolution.pieces.p m (T w)≤C*S.resolution.pieces.p k w.val)→
        S.resolution.pieces.p m (originalU11WordMap_value851 S W hW T hT x)≤C*S.resolution.pieces.p k x :=
  (originalU11WordMap_canonicalExists851 S W hW T hT x).choose_spec

def originalU11WordMap_extend851 : Module.End ℂ S.resolution.smooth where
  toFun:=originalU11WordMap_value851 S W hW T hT
  map_add' := by
    intro x y
    obtain ⟨u,hu⟩:=originalU11JointApprox851 S hW x
    obtain ⟨v,hv⟩:=originalU11JointApprox851 S hW y
    have hx:=
      (originalU11WordMap_value_spec851 S W hW T hT x).1 u hu
    have hy:=
      (originalU11WordMap_value_spec851 S W hW T hT y).1 v hv
    have hxy:=
      (originalU11WordMap_value_spec851 S W hW T hT (x+y)).1
        (fun n=>u n+v n) (OriginalU11WordApprox851.add S hu hv)
    apply Subtype.ext
    exact tendsto_nhds_unique hxy ((hx.add hy).congr' (Eventually.of_forall fun n=>by
      change (T (u n):H)+(T (v n):H)=(T (u n+v n):H)
      rw [map_add,Submodule.coe_add]))
  map_smul' := by
    intro c x
    obtain ⟨u,hu⟩:=originalU11JointApprox851 S hW x
    have hx:=
      (originalU11WordMap_value_spec851 S W hW T hT x).1 u hu
    have hcx:=
      (originalU11WordMap_value_spec851 S W hW T hT (c • x)).1
        (fun n=>c • u n) (OriginalU11WordApprox851.smul S hu c)
    apply Subtype.ext
    exact tendsto_nhds_unique hcx ((tendsto_const_nhds.smul hx :
      Tendsto (fun n=>c • (T (u n):H)) atTop
        (𝓝 (c • (originalU11WordMap_value851 S W hW T hT x:H)))).congr'
      (Eventually.of_forall fun n=>by
        change c • (T (u n):H)=(T (c • u n):H)
        rw [map_smul,Submodule.coe_smul]))

theorem originalU11WordMap_extend_read851 (w:W):
    originalU11WordMap_extend851 S W hW T hT w.val=T w:=by
  apply Subtype.ext
  exact tendsto_nhds_unique ((originalU11WordMap_value_spec851 S W hW T hT w.val).1
    (fun _=>w) (OriginalU11WordApprox851.constant S w)) tendsto_const_nhds

theorem originalU11WordMap_extend_regular851:
    ActualSeminormRegular S (originalU11WordMap_extend851 S W hW T hT):=by
  intro m
  obtain ⟨k,C,hC,hb⟩:=hT m
  exact ⟨k,C,hC,fun x=>(originalU11WordMap_value_spec851 S W hW T hT x).2 m k C hC hb⟩

#print axioms XuGap.NativeSchwartz.originalU11WordMap_canonicalExists851
#print axioms XuGap.NativeSchwartz.originalU11WordMap_value_spec851
#print axioms XuGap.NativeSchwartz.originalU11WordMap_extend851
#print axioms XuGap.NativeSchwartz.originalU11WordMap_extend_read851
#print axioms XuGap.NativeSchwartz.originalU11WordMap_extend_regular851
end XuGap.NativeSchwartz
