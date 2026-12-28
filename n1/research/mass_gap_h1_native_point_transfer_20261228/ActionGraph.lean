import D4Bridge.ActionBound
import Mathlib.Topology.Baire.LocallyCompactRegular

/-! Continuity of the transformed readings follows from a common open patch and the group law. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {H Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H} (L : LorentzAction J Λ)

variable [SecondCountableTopology Λ]

theorem patch_continuous (n : ℕ) (P : PointForm J.resolution.pieces) (x y : J.resolution.smooth) :
    ContinuousOn (fun g => P.read 0 (L.transform g x) (L.transform g y)) (graphPatch L n) := by
  apply continuousOn_iff_continuous_restrict.mpr
  apply SeqContinuous.continuous
  intro f z h
  have lim (a : J.resolution.smooth) (m : ℕ) :
      Tendsto (fun i => J.resolution.pieces.p m
        (L.transform (f i) a - L.transform z a)) atTop (𝓝 0) := by
    have u := ((L.continuous a).comp continuous_subtype_val).continuousAt.tendsto.comp h
    exact bounded_graph_limit J.resolution u (fun i => graph_patch_bound L (f i).property a _)
  obtain ⟨d,hd,e⟩ := P.approximate (lim x (P.m+2)) (lim y (P.m+2))
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun i => e i 0) hd)

variable [IsTopologicalGroup Λ] [LocallyCompactSpace Λ]

theorem transformed_continuous (P : PointForm J.resolution.pieces) (x y : J.resolution.smooth) :
    Continuous (fun g => P.read 0 (L.transform g x) (L.transform g y)) := by
  have cover : ⋃ n, graphPatch L n = univ :=
    eq_univ_of_forall fun g => mem_iUnion.mpr (graph_patch_mem L g)
  obtain ⟨n,l,hl⟩ := nonempty_interior_of_iUnion_of_closed (graph_patch_closed L) cover
  apply continuous_iff_continuousAt.mpr
  intro g
  let k := g⁻¹*l
  have hk : graphPatch L n ∈ 𝓝 (g*k) := by
    simpa only [k,mul_inv_cancel_left] using mem_interior_iff_mem_nhds.mp hl
  have t (w : J.resolution.smooth) (b : Λ) :
      L.transform (b*k) (L.transform k⁻¹ w) = L.transform b w := by
    apply Subtype.ext
    change (L.motion (b*k)).W ((L.motion k⁻¹).W w) = _
    rw [← L.product,mul_inv_cancel_right]
    rfl
  have u := (patch_continuous L n P (L.transform k⁻¹ x)
    (L.transform k⁻¹ y)).continuousAt hk
  have d : ContinuousAt (fun b => b*k) g := (continuous_id.mul continuous_const).continuousAt
  have a := u.comp (f := fun b => b*k) d
  simpa only [Function.comp_def,id_eq,t] using a

#print axioms XuGap.NativeSchwartz.patch_continuous
#print axioms XuGap.NativeSchwartz.transformed_continuous
end XuGap.NativeSchwartz
