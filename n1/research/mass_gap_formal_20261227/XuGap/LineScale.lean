import XuGap.ReferencePair
import XuGap.LowComponent
import XuGap.UniformAlgebra

/-!
# Pair normalization with actual displaced fields
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}


variable {p q : Bool} {u v : V} {r R Δ Γ : ℝ} {b : ContDiffBump (0:ℝ)}

theorem MultipletChart.pair_line (h : x ≠ y) (hu : SingleParity F p u)
    (hv : SingleParity F q v) (c : ℝ) :
    C.pair e h u v c = C.linePair physicalUnit x y u v (e:ℝ)⁻¹ (c*e) := by
  let r := ‖y-x‖/16
  have ht := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h))
  have hr : 0 < r := by unfold r; positivity
  let b : ContDiffBump (0:ℝ) := ⟨r/2,r,by positivity,by linarith⟩
  have hs : 6*(r+b.rOut) < ‖y-x‖ := by change 6*(r+r) < _; unfold r; linarith
  have hp := (C.approx hu physicalUnit hr).reference_pair e (C.approx hv physicalUnit hr)
    hr.le (C.coherent _ _) (C.coherent _ _) hs c
  have he (w : V) : (fun t : ℝ => C.scaledPoint physicalUnit w (t*e)) =
      C.scaledPoint e w := by funext; simp only [scaledPoint,physicalUnit,mul_one]
  rw [he,he] at hp
  exact hp

theorem MultipletChart.pair_magnify (h : x ≠ y) (Δ Γ : ℝ) (u v : V) :
    J.atPair e x y (magnify Δ (C.full u) e) (magnify Γ (C.full v) e) =
      (↑(((e:ℝ)⁻¹)^(Δ+Γ)) : ℂ) • C.pair e h u v := by
  let z : ℂ := ↑(((e:ℝ)⁻¹)^Δ)
  let w : ℂ := ↑(((e:ℝ)⁻¹)^Γ)
  change pairSlice J e (J.atLocation e x (z • C.scaledPoint e u))
    (J.atLocation e y (w • C.scaledPoint e v)) = _
  rw [map_smul,map_smul]
  have ha := (C.pair_sum e h u v).scale_left z
  have hb := ha.1.scale_right w
  change pairSlice J e (z • C.site e x u) (w • C.site e y v) = _
  rw [hb.2,ha.2,smul_smul,Real.rpow_add (inv_pos.mpr e.property.1),Complex.ofReal_mul,mul_comm w]
  rfl

#print axioms XuGap.MultipletChart.pair_line
#print axioms XuGap.MultipletChart.pair_magnify

end XuGap
