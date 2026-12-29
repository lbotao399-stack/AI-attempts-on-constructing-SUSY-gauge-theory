import XuGap.ActualSeminormRegular
import XuGap.Superalgebra

/-! Original positive-time word images on the physical smooth domain.
Extend normalized flux equations by graph continuity, without already
assuming a Superalgebra on that domain. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
namespace NativeSchwartz

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S : JointSpectrum H)
local notation "D" => S.resolution.smooth
local notation "p" => S.resolution.pieces.p

def OriginalWordGraphDense851 (W : Submodule ℂ D) : Prop :=
  ∀ (v : D) (m : ℕ), ∃ u : ℕ → W,
    Tendsto (fun n => p m ((u n).val - v)) atTop (𝓝 0)

theorem originalGraphApprox_map851 {A : Module.End ℂ D}
    (_hA : ActualSeminormRegular S A) {v : D} {u : ℕ → D}
    {k : ℕ} {C : ℝ} (_hC : 0≤C)
    (h : ∀ x : D, p 2 (A x) ≤ C*p k x)
    (ht : Tendsto (fun n=>p k (u n-v)) atTop (𝓝 0)) :
    Tendsto (fun n=>(A (u n):H)) atTop (𝓝 (A v:H)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g:=fun n=>2*C*p k (u n-v)) (fun _=>norm_nonneg _) (fun n=>?_) ?_
  · rw [← Submodule.coe_sub,←map_sub]
    exact (S.resolution.norm_bound _).trans (by
      change _ ≤ 2*C*p k (u n-v)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (h _) (by norm_num))
  simpa using ht.const_mul (2*C)

theorem originalGraphApprox_mono851 {u : ℕ → D} {v : D} {k m : ℕ}
    (hkm:k≤m) (ht:Tendsto (fun n=>p m (u n-v)) atTop (𝓝 0)):
    Tendsto (fun n=>p k (u n-v)) atTop (𝓝 0) :=
  squeeze_zero (fun _=>apply_nonneg _ _) (fun _=>S.resolution.pieces.mono hkm _) ht

theorem originalGraphDense_eq851 {W : Submodule ℂ D}
    (hW : OriginalWordGraphDense851 S W) {A B : Module.End ℂ D}
    (hA : ActualSeminormRegular S A) (hB : ActualSeminormRegular S B)
    (h : ∀ u : W, A u.val=B u.val) : A=B := by
  ext v
  obtain ⟨ka,C,hC,hAb⟩:=hA 2
  obtain ⟨kb,K,hK,hBb⟩:=hB 2
  obtain ⟨u,hu⟩:=hW v (max ka kb)
  let f : ℕ→D := fun n=>(u n).val
  have hfa:=originalGraphApprox_map851 S hA hC hAb
    (originalGraphApprox_mono851 S (u:=f) (le_max_left ka kb) hu)
  have hfb:=originalGraphApprox_map851 S hB hK hBb
    (originalGraphApprox_mono851 S (u:=f) (le_max_right ka kb) hu)
  exact tendsto_nhds_unique hfa (hfb.congr' (Eventually.of_forall fun n=>
    congrArg (fun w:D=>(w:H)) (h (u n)).symm))

theorem originalGraphDense_adjoint851 {W : Submodule ℂ D}
    (hW : OriginalWordGraphDense851 S W) {A B : Module.End ℂ D}
    (hA : ActualSeminormRegular S A) (hB : ActualSeminormRegular S B)
    (h : ∀ x y : W, ⟪(A x.val:H),(y.val:H)⟫_ℂ=⟪(x.val:H),(B y.val:H)⟫_ℂ)
    (x y : D) : ⟪(A x:H),(y:H)⟫_ℂ=⟪(x:H),(B y:H)⟫_ℂ := by
  obtain ⟨ka,C,hC,hAb⟩:=hA 2
  obtain ⟨kb,K,hK,hBb⟩:=hB 2
  obtain ⟨u,hu⟩:=hW x (max ka 2)
  obtain ⟨v,hv⟩:=hW y (max kb 2)
  let f : ℕ→D := fun n=>(u n).val
  let g : ℕ→D := fun n=>(v n).val
  have hfa:=originalGraphApprox_map851 S hA hC hAb
    (originalGraphApprox_mono851 S (u:=f) (le_max_left ka 2) hu)
  have hgb:=originalGraphApprox_map851 S hB hK hBb
    (originalGraphApprox_mono851 S (u:=g) (le_max_left kb 2) hv)
  have hid : ∀ z : D, p 2 ((1:Module.End ℂ D) z)≤1*p 2 z:=by simp
  have hf:=originalGraphApprox_map851 S (ActualSeminormRegular.one S) zero_le_one hid
    (originalGraphApprox_mono851 S (u:=f) (le_max_right ka 2) hu)
  have hg:=originalGraphApprox_map851 S (ActualSeminormRegular.one S) zero_le_one hid
    (originalGraphApprox_mono851 S (u:=g) (le_max_right kb 2) hv)
  exact tendsto_nhds_unique (hfa.inner hg)
    ((hf.inner hgb).congr' (Eventually.of_forall fun n=>(h (u n) (v n)).symm))

#print axioms XuGap.NativeSchwartz.originalGraphApprox_map851
#print axioms XuGap.NativeSchwartz.originalGraphApprox_mono851
#print axioms XuGap.NativeSchwartz.originalGraphDense_eq851
#print axioms XuGap.NativeSchwartz.originalGraphDense_adjoint851
end NativeSchwartz
end XuGap
