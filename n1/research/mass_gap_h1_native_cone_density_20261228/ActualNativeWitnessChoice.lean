import XuGap.ActualFiniteBandUltralimitNativeWitness
import Mathlib.Analysis.NormedSpace.OperatorNorm.NNNorm
noncomputable section
open Filter
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0≤e n)
variable (B : NativeCutBlocks S e)
theorem actualNativeWitness_of_normLower (c : ℝ) (hc : 0<c)
    (hw : ∀ᶠ i in (U : Filter ℕ), c<‖B.data 1 1 i‖) :
    ∃ u v : ActualUltraPreHilbert U S e he, ∀ᶠ i in (U : Filter ℕ),
      c^2≤(⟪u.seq.val i,B.data 1 1 i (v.seq.val i)⟫_ℂ).re := by
  classical
  have hchoice (i : ℕ) : ∃ v : H, ‖v‖≤1 ∧
      (c<‖B.data 1 1 i‖ → c<‖B.data 1 1 i v‖) := by
    by_cases hi : c<‖B.data 1 1 i‖
    · obtain ⟨x,hx,hBx⟩ := (B.data 1 1 i).exists_lt_apply_of_lt_opNorm hi
      exact ⟨x,hx.le,fun _ => hBx⟩
    · exact ⟨0,by simp,fun h => (hi h).elim⟩
  choose z hz hpeak using hchoice
  let v : ℕ → H := fun i => S.cut (e i*1) (z i)
  let u : ℕ → H := fun i => B.data 1 1 i (v i)
  have hv (i : ℕ) : S.cut (e i*1) (v i)=v i := (S.cut_band _).idem _
  have hvn (i : ℕ) : ‖v i‖≤1 := by
    exact ((S.cut (e i*1)).le_of_opNorm_le (S.cut_band _).contraction _).trans (by
      rw [one_mul]; exact hz i)
  have hu (i : ℕ) : S.cut (e i*1) (u i)=u i := by
    simpa [u,ContinuousLinearMap.mul_apply] using DFunLike.congr_fun (B.left 1 1 i) (v i)
  obtain ⟨K,hK⟩ := B.size 1 1
  have hK0 : 0≤K := (ContinuousLinearMap.opNorm_nonneg _).trans (hK 0)
  have hun (i : ℕ) : ‖u i‖≤K := ((B.data 1 1 i).le_of_opNorm_le (hK i) _).trans
    (mul_le_of_le_one_right hK0 (hvn i))
  let V : ActualUltraPreHilbert U S e he :=
    ⟨⟨v,⟨1,1,zero_le_one,hv,hvn⟩⟩⟩
  let W : ActualUltraPreHilbert U S e he :=
    ⟨⟨u,⟨1,K,zero_le_one,hu,hun⟩⟩⟩
  refine ⟨W,V,?_⟩
  filter_upwards [hw] with i hi
  change c^2≤(⟪u i,u i⟫_ℂ).re
  change c^2 ≤ RCLike.re ⟪u i,u i⟫_ℂ
  rw [inner_self_eq_norm_sq]
  have hi' : c<‖u i‖ := by
    change c<‖B.data 1 1 i (S.cut (e i*1) (z i))‖
    have hr : B.data 1 1 i*S.cut (e i*1)=B.data 1 1 i := by
      simpa using B.right 1 (le_refl (1:ℕ)) i
    rw [← ContinuousLinearMap.mul_apply,hr]
    exact hpeak i hi
  exact pow_le_pow_left₀ hc.le hi'.le 2

#print axioms XuGap.ActualUltraPreHilbert.actualNativeWitness_of_normLower
end ActualUltraPreHilbert
end XuGap
