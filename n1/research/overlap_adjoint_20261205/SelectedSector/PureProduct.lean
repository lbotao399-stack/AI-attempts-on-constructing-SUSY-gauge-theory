import SelectedSector.PointPair
import XuGap.VacuumCut
import XuGap.SeparatedRadius

/-! Only uniqueness of invariant vectors is used for this zero cut.
No positive threshold is needed for exact factorization. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    (Z : ContinuumSector J Λ ι) {i : ι}

theorem vacuum_single (i : ι) (f : OriginalRealCompactTest) (hf : (∫ x, f.val x) = 1) :
    ⟪(Z.fields.vacuum:H),single Z.fields i f⟫_ℂ = point Z.fields i := by
  have eq (x : Momentum) :
      (Z.fields.form i).read x Z.fields.vacuum Z.fields.vacuum = point Z.fields i := by
    have h : J.translate x Z.fields.vacuum = Z.fields.vacuum :=
      Subtype.ext (J.fixed_of_ground Z.ground _)
    simpa only [point,zero_add,h] using Z.translate i 0 x Z.fields.vacuum Z.fields.vacuum
  have h := Z.fields.sample i f.val f.property.1 Z.fields.vacuum Z.fields.vacuum
  simp_rw [eq] at h
  rw [integral_mul_const,hf,one_mul] at h
  exact h

theorem vacuum_ordered (h : Chiral Z.fields i) (f g : OriginalRealCompactTest)
    (hf : (∫ x, f.val x) = 1) (hg : (∫ x, g.val x) = 1) :
    ⟪(Z.fields.vacuum:H),ordered Z.fields i f g⟫_ℂ = point Z.fields i ^ 2 := by
  have e := J.vacuum_projection _ Z.fields.normalized Z.ground Z.unique
  have a := h.product (Z.generators 0) Z.ground f g
  rw [corner_vacuum Z.ground,e (single _ _ g),vacuum_single Z i g hg,map_smul,
    corner_vacuum Z.ground,e (single _ _ f),vacuum_single Z i f hf,smul_smul,←sq] at a
  rw [←Z.ground,(J.cut_band 0).hermitian,a,inner_smul_right,inner_self_eq_norm_sq_to_K,
    Z.fields.normalized]
  simp

/-- One fixed nonzero equal-time separation. The Wick boundary
identification is needed only along this sequence of compact tests. -/
def VacuumSite (Z : ContinuumSector J Λ ι) (i : ι) (r : ℝ) (f : SitePair → ℂ) : Prop :=
  ∃ (v : Spatial) (d : ℝ) (h : 0 < d), ‖v‖ = 1 ∧ d/2 < r ∧
    Tendsto (fun k => ⟪(Z.fields.vacuum:H),ordered Z.fields i
      (probe (spaceVector ((-d/2) • v)) (narrow h k))
      (probe (spaceVector ((d/2) • v)) (narrow h k))⟫_ℂ)
      atTop (𝓝 (f (spaceVector ((-d/2) • v),spaceVector ((d/2) • v))))

variable {Z} {r : ℝ} {f : SitePair → ℂ}

theorem VacuumSite.read (a : VacuumSite Z i r f) (h : Chiral Z.fields i) :
    ∃ x : Momentum, x ≠ 0 ∧ ‖x‖ < r ∧ f (x,-x) = point Z.fields i ^ 2 := by
  obtain ⟨v,d,hd,hv,hr,b⟩ := a
  let x := spaceVector ((-d/2) • v)
  have hn : ‖x‖ = d/2 := by
    unfold x
    rw [spaceVector_norm,norm_smul,hv,mul_one,Real.norm_eq_abs,
      neg_div,abs_neg,abs_of_pos (half_pos hd)]
  refine ⟨x,norm_pos_iff.mp ((half_pos hd).trans_eq hn.symm),hn.trans_lt hr,?_⟩
  rw [show -x = spaceVector ((d/2) • v) by unfold x; rw [neg_div,neg_smul,map_neg,neg_neg]]
  apply tendsto_nhds_unique b
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun _ =>
    (vacuum_ordered Z h _ _ (probe_mass _ _) (probe_mass _ _)).symm)

#print axioms XuGap.SelectedSector.vacuum_single
#print axioms XuGap.SelectedSector.vacuum_ordered
#print axioms XuGap.SelectedSector.VacuumSite
#print axioms XuGap.SelectedSector.VacuumSite.read
end XuGap.SelectedSector
