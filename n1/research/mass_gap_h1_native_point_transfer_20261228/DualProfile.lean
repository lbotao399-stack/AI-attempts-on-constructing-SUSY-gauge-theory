import D4Bridge.EvenProfiles

/-! Moving the adjoint through the integral only uses a fixed band.
The translated point operators are norm continuous on this band. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H ι Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    (Z : ContinuumSector J Λ ι) (a : ι)

theorem read_adjoint (χ : CompactTransfer) {E : ℝ} (he : 0 ≤ E) (s : ℝ) :
    (localRead (Z.fields.form a) χ.test E s).adjoint =
      localRead (Z.fields.form (Z.fields.conjugate a)) χ.reverse.test E s := by
  let A := Z.fields.form a
  have ht : RegularBand (fun x => J.transport x (originOp A E)) := by
    have h := J.moving_regular (originOp A E) he 1
    have k : compressed (J.cut E) (originOp A E) = originOp A E :=
      physicalPoint_nested A le_rfl _
    have eq : J.moving (originOp A E) E 1 = fun x => J.transport x (originOp A E) := by
      funext x
      rw [JointSpectrum.moving,one_smul,k]
    rwa [eq] at h
  let L : (H →L[ℂ] H) →L[ℝ] (H →L[ℂ] H) :=
    { toFun := ContinuousLinearMap.adjoint
      map_add' := map_add _
      map_smul' := by
        intro c u
        simp only [← Complex.coe_smul,map_smulₛₗ,Complex.conj_ofReal,RingHom.id_apply]
      cont := ContinuousLinearMap.adjoint.continuous }
  change L (∫ x, inverseKernel χ.test x • J.transport (shellShift s x) (originOp A E)) =
    ∫ x, inverseKernel χ.reverse.test x • J.transport (shellShift s x)
      (physicalPoint (Z.fields.form (Z.fields.conjugate a)) E 0)
  rw [← L.integral_comp_comm (ht.integrable _ _)]
  apply integral_congr_ae
  filter_upwards with x
  change ContinuousLinearMap.adjoint (_ • J.transport _ (originOp A E)) = _
  rw [map_smulₛₗ,J.transport_adjoint,χ.reverse_inverse,physical_conjugate]
  rfl

theorem dual_ring_norm {E : ℝ} (he : 0 ≤ E) (s : ℝ) :
    ‖localRead (Z.fields.form (Z.fields.conjugate a)) centerRing.test E s‖ =
    ‖localRead (Z.fields.form a) centerRing.test E s‖ := by
  have h := read_adjoint Z a centerRing he s
  rw [reverse_ring] at h
  rw [← h,ContinuousLinearMap.adjoint.norm_map]

theorem dual_small {d : ℝ} (h : SmallAnnuli (Z.fields.form a) d) :
    SmallAnnuli (Z.fields.form (Z.fields.conjugate a)) d := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun b hb hu => ?_⟩
  obtain ⟨hz,hg⟩ := h b hb hu
  constructor
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine (tendsto_zero_iff_norm_tendsto_zero.mp hz).congr' (Eventually.of_forall fun k => ?_)
    have u := read_adjoint Z a centerTest hb.le (shrinkingTransfer b k)
    rw [reverse_center] at u
    exact (congrArg norm u.symm |>.trans (ContinuousLinearMap.adjoint.norm_map _)).symm
  intro t ht ht'
  rw [dual_ring_norm Z a hb.le]
  exact hg t ht ht'

#print axioms XuGap.NativeSchwartz.read_adjoint
#print axioms XuGap.NativeSchwartz.dual_ring_norm
#print axioms XuGap.NativeSchwartz.dual_small
end XuGap.NativeSchwartz
