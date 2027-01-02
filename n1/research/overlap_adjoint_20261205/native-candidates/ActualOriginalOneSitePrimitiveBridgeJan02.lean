import ActualKernelReindex
import XuGap.ActualU1GaugeAdmissionU01
import XuGap.ActualU1AdjointAlgebraU01
import Paper.Index

/-!
Source candidate for the exact single-site original U01 field to the
native Paper path primitives. This is only a pointwise coordinate
conversion, with no change of the original physical Haar measure and
no use of the doubled target fermionLinks. Strict replay pending.
-/
noncomputable section
namespace Step17Source.Occupied.OriginalOneSitePrimitiveBridgeJan02
open Matrix Complex
open scoped Matrix.Norms.L2Operator BigOperators
open Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualU1GaugeAdmissionU01

/-- Inverse of the already verified sourceLink on the very same
fundamental SU2 matrix, not a new group-valued field. -/
def paperLink (u : SU2) : Paper.SU2 :=
  ⟨fundamental u, mem_specialUnitaryGroup_iff.mpr ⟨u.val.property,u.property⟩⟩

@[simp] theorem paperLink_matrix (u : SU2) : (paperLink u).val = fundamental u := rfl
@[simp] theorem link_round_left (u : SU2) : sourceLink (paperLink u) = u := by
  apply Subtype.ext
  apply Subtype.ext
  rfl
@[simp] theorem link_round_right (u : Paper.SU2) : paperLink (sourceLink u) = u := by
  apply Subtype.ext
  rfl

theorem paperLink_mul (u v : SU2) : paperLink (u*v) = paperLink u * paperLink v := by
  apply Subtype.ext
  rfl
theorem paperLink_inv (u : SU2) : paperLink u⁻¹ = (paperLink u)⁻¹ := by
  apply Subtype.ext
  rfl

variable (N : ℕ+)
local instance : NeZero N.val := ⟨N.ne_zero⟩

/-- Inverse of sourceConfig at the same arbitrary seam cut. Both fields
have n^4 sites. The original continuous measure can stay in Config n. -/
def paperConfig (cut : Paper.Lattice N) (U : Config N.val) : Paper.GaugeField N :=
  fun l => paperLink (U ((siteEquiv N cut).symm l.1,l.2))

@[simp] theorem config_round_left (cut : Paper.Lattice N) (U : Config N.val) :
    sourceConfig N cut (paperConfig N cut U) = U := by
  funext l
  simp [sourceConfig,paperConfig]

@[simp] theorem config_round_right (cut : Paper.Lattice N) (U : Paper.GaugeField N) :
    paperConfig N cut (sourceConfig N cut U) = U := by
  funext l
  simp [sourceConfig,paperConfig]

theorem paperPlaquette_group (cut : Paper.Lattice N) (U : Config N.val)
    (x : Site N.val) (i j : Fin 4) :
    Paper.plaquette (paperConfig N cut U) (siteEquiv N cut x) i j =
      paperLink (plaquetteGroup U x i j) := by
  unfold Paper.plaquette
  rw [← advance_equal N cut x i, ← advance_equal N cut x j]
  simp only [paperConfig,Equiv.symm_apply_apply,plaquetteGroup,paperLink_mul,paperLink_inv,
    mul_inv_rev,mul_assoc]

theorem paperPlaquette_matrix (cut : Paper.Lattice N) (U : Config N.val)
    (x : Site N.val) (i j : Fin 4) :
    (Paper.plaquette (paperConfig N cut U) (siteEquiv N cut x) i j).val =
      plaquette U x i j := by
  rw [paperPlaquette_group, paperLink_matrix, plaquette_group_matrix]

theorem reverse_plaquette (U : Config N.val) (x : Site N.val) (i j : Fin 4) :
    plaquetteGroup U x i j = (plaquetteGroup U x j i)⁻¹ := by
  simp [plaquetteGroup,mul_inv_rev,mul_assoc]

theorem fundamental_reverse_chord (U : Config N.val) (x : Site N.val) (i j : Fin 4) :
    ‖(1:Mat2)-fundamental (plaquetteGroup U x i j)‖ =
      ‖(1:Mat2)-fundamental (plaquetteGroup U x j i)‖ := by
  rw [reverse_plaquette N U x i j,fund_inv]
  rw [show (1:Mat2)-star (fundamental (plaquetteGroup U x j i)) =
      star ((1:Mat2)-fundamental (plaquetteGroup U x j i)) by simp]
  exact norm_star _

/-- This works equally on the true original collar and the repaired
smaller physical cap. The strict sharp adjoint estimate is the exact
Paper.Index.adjoint_near, not the coarse factor-three U01 lemma. -/
theorem regular_of_fundamental_cap (cut : Paper.Lattice N) (U : Config N.val)
    (hcap : ∀ x i j, i<j → ‖(1:Mat2)-plaquette U x i j‖ < (1/120:ℝ)) :
    Paper.Regular (paperConfig N cut U) := by
  intro y i j hij
  let x := (siteEquiv N cut).symm y
  have hy : siteEquiv N cut x = y := (siteEquiv N cut).apply_symm_apply y
  rw [← hy]
  have hmat : ‖(1:Mat2)- (Paper.plaquette (paperConfig N cut U)
      (siteEquiv N cut x) i j).val‖ < (1/120:ℝ) := by
    rw [paperPlaquette_matrix]
    by_cases h : i<j
    · exact hcap x i j h
    · have h' : j<i := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hij)
      rw [← plaquette_group_matrix, fundamental_reverse_chord N U x i j, plaquette_group_matrix]
      exact hcap x j i h'
  have hp := Paper.adjoint_near (Paper.plaquette (paperConfig N cut U)
    (siteEquiv N cut x) i j)
  rw [norm_sub_rev _ (1:Mat2)] at hp
  linarith

theorem regular_on_original_support (cut : Paper.Lattice N) (U : Config N.val)
    (β : ℝ) (hw : gaugeDensity β U ≠ 0) :
    Paper.Regular (paperConfig N cut U) := by
  apply regular_of_fundamental_cap N cut U
  intro x i j hij
  exact actual_plaquette_admitted β U hw x i j hij

theorem sharp_original_adjoint_chord (u : SU2) :
    ‖XuGap.ActualU1AdjointAlgebraU01.adMatrix u-1‖ ≤
       2*‖(1:Mat2)-fundamental u‖ := by
  have he : XuGap.ActualU1AdjointAlgebraU01.adMatrix u = Paper.adjoint (paperLink u) := by
    ext i j
    change (adjColor u i j:ℂ) = _
    simpa only [link_round_left] using color_equal (paperLink u) i j
  rw [he]
  have h := Paper.adjoint_near (paperLink u)
  simpa only [paperLink_matrix,norm_sub_rev (fundamental u) (1:Mat2)] using h

/-- Exact original same one-site AP overlap operator in the actual native
path generator's coordinates, on the whole original supported collar. -/
theorem overlap_on_original_support (cut : Paper.Lattice N) (U : Config N.val)
    (β : ℝ) (hw : gaugeDensity β U ≠ 0) :
    reindexOp N cut (overlap U) = Paper.overlap cut (paperConfig N cut U) := by
  have h := overlap_equal N cut (paperConfig N cut U) (regular_on_original_support N cut U β hw)
  simpa only [config_round_left] using h

end Step17Source.Occupied.OriginalOneSitePrimitiveBridgeJan02
end
#print axioms Step17Source.Occupied.OriginalOneSitePrimitiveBridgeJan02.regular_on_original_support
#print axioms Step17Source.Occupied.OriginalOneSitePrimitiveBridgeJan02.sharp_original_adjoint_chord
#print axioms Step17Source.Occupied.OriginalOneSitePrimitiveBridgeJan02.overlap_on_original_support
