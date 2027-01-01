import TargetReconstruction.OneLattice.Nodes
import TargetReconstruction.BoundaryValues.Tensor
import SchwartzKernel.Kernel

namespace TargetReconstruction.OneLattice
open Filter Paper Boundary SchwartzKernel
open scoped Topology SchwartzMap OnePoint
noncomputable section

variable {k : ℕ}

/-- A linear form evaluated on products. -/
private def onProducts (A : Joint k →L[ℂ] ℂ) : MultilinearMap ℂ (fun _ : Fin k => Test) ℂ where
  toFun g := A (tensor g)
  map_update_add' g i x y := map_add (A.comp (tensorCLM g i)) x y
  map_update_smul' g i c x := map_smul (A.comp (tensorCLM g i)) c x

/-- A single product of seminorms controls all weights and orders up to `m`. -/
private theorem tensor_estimate (k m : ℕ) :
    ∃ B : ℝ, ∀ g : Fin k → Test, sn m (tensor g) ≤ B * ∏ j, sn m (g j) := by
  choose K hK h using tensor_bound (ι := Fin k) (E := Space)
  let b (p : ℕ × ℕ) := K p.1 p.2 * (2 ^ p.1) ^ k
  have hb (p) : 0 ≤ b p := mul_nonneg (hK _ _) (by positivity)
  refine ⟨∑ p ∈ Finset.Iic (m, m), b p, fun g => ?_⟩
  have hp : 0 ≤ ∏ j, sn m (g j) := Finset.prod_nonneg fun _ _ => sn_nonneg _ _
  refine sn_le (mul_nonneg (Finset.sum_nonneg fun p _ => hb p) hp) fun r hr n hn x => ?_
  have hmn : (r, n) ≤ (m, m) := Prod.mk_le_mk.mpr ⟨hr, hn⟩
  have hs : semi r n (E := Space) ≤ sn m := Finset.sup_mono (Finset.Iic_subset_Iic.mpr hmn)
  have hb' : b (r, n) ≤ ∑ p ∈ Finset.Iic (m, m), b p :=
    Finset.single_le_sum (fun p _ => hb p) (Finset.mem_Iic.mpr hmn)
  refine (h r n g x).trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_assoc]
  exact mul_le_mul hb' (Finset.prod_le_prod (fun _ _ => apply_nonneg _ _) fun j _ => hs (g j))
    (Finset.prod_nonneg fun _ _ => apply_nonneg _ _) ((hb _).trans hb')

private theorem continuous_onProducts (A : Joint k →L[ℂ] ℂ) : Continuous fun g => onProducts A g := by
  obtain ⟨C, m, hC, hA⟩ := exists_sn_clm A
  obtain ⟨B, hB⟩ := tensor_estimate k m
  refine multi_continuous (sn m) (id : Test → Test) ?_ (onProducts A) (C * B) ?_
  · intro f
    have hc : Continuous fun a : Test => sn m (a - f) := (continuous_sn m).comp (continuous_id.sub continuous_const)
    simpa using hc.tendsto f
  · intro g
    rw [mul_assoc]
    exact (hA (tensor g)).trans (mul_le_mul_of_nonneg_left (hB g) hC)

private theorem seq_ext {f g : C(OnePoint ℕ, ℂ)} (h : ∀ n : ℕ, f n = g n) : f = g :=
  DFunLike.coe_injective (OnePoint.denseRange_coe.equalizer f.continuous g.continuous (funext h))

/-- Apply the kernel theorem with values in the space of convergent sequences. -/
theorem limitNode (hb : BoundNode) : LimitNode := by
  intro k A h
  let L (n : ℕ) := onProducts (A n)
  choose z hz using fun g : Fin k → Test => h g (tensor g) (fun _ => rfl)
  let W : MultilinearMap ℂ (fun _ : Fin k => Test) C(OnePoint ℕ, ℂ) :=
    { toFun := fun g => OnePoint.continuousMapMkNat (fun n => L n g) (z g) (hz g)
      map_update_add' := fun g i x y => seq_ext fun n => (L n).map_update_add g i x y
      map_update_smul' := fun g i c x => seq_ext fun n => (L n).map_update_smul g i c x }
  obtain ⟨B, m, hB, hL⟩ := hb k L (fun n => continuous_onProducts (A n))
    (fun g => ⟨‖W g‖, fun n => (W g).norm_coe_le_norm n⟩)
  have hW (g) : ‖W g‖ ≤ B * ∏ j, sn m (g j) := by
    refine (W g).norm_le_of_nonempty.mpr (OnePoint.forall.mpr ⟨?_, fun n => hL n g⟩)
    exact le_of_tendsto' (hz g).norm fun n => hL n g
  obtain ⟨Φ, hΦ⟩ := exists_kernel W B hB m hW
  have he (n : ℕ) : (ContinuousMap.evalCLM ℂ (n : OnePoint ℕ)).comp Φ = A n := by
    apply ContinuousLinearMap.ext_on (products_dense Space k)
    rintro P ⟨g, _, hg⟩
    change Φ P n = A n P
    rw [hΦ g P hg]
    have e : P = tensor g := SchwartzMap.ext hg
    rw [e]
    rfl
  refine ⟨(ContinuousMap.evalCLM ℂ (∞ : OnePoint ℕ)).comp Φ, fun P => ?_⟩
  simp_rw [← he]
  exact (OnePoint.continuous_iff_from_nat (Φ P)).mp (Φ P).continuous

end
end TargetReconstruction.OneLattice
