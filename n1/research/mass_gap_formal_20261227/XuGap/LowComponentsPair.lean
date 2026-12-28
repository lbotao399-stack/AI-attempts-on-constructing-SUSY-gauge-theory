import XuGap.LineScale
import XuGap.LineWords

/-!
# A uniform polynomial bound at all reciprocal separations

The fixed enlarged radius 1 + ‖x‖ is independent of the scale.
The short exchange time may depend on the two distinct sites.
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


variable {C} {p q : Bool} {u v : V} {r R Δ Γ : ℝ} {b : ContDiffBump (0:ℝ)}

theorem LowComponent.product (d : LowComponent C p u Δ) (f : LowComponent C q v Γ)
    (h : x ≠ y) (hr : 0 < r) (hs : 6*(r+b.rOut) < ‖y-x‖)
    (hx : r+‖x‖ ≤ R) (hy : r+‖y‖ ≤ R) :
    UniformSlice Z R (p ^^ q)
      (fun e => magnify (Δ+Γ) (C.linePair physicalUnit x y u v (e:ℝ)⁻¹) e) := by
  apply ((d.uniform hr).product (f.uniform hr) hs hx hy).congr
  intro e c _
  rw [C.pair_magnify e h,Pi.smul_apply,C.pair_line e h d.parity.1 f.parity.1]
  rfl

theorem LowComponent.opposite (d : LowComponent C p u Δ) (f : LowComponent C q v Γ)
    (hx : x ≠ 0) :
    UniformSlice Z (1+‖x‖) (p ^^ q)
      (fun e => magnify (Δ+Γ) (C.linePair physicalUnit x (-x) u v (e:ℝ)⁻¹) e) := by
  have h : x ≠ -x := by simpa only [one_smul] using two_sites zero_lt_one hx
  let r := min (1:ℝ) (‖-x-x‖/16)
  have ht := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h))
  have hr : 0 < r := by unfold r; positivity
  let b : ContDiffBump (0:ℝ) := ⟨r/2,r,by positivity,by linarith⟩
  have hs : 6*(r+b.rOut) < ‖-x-x‖ := by
    change 6*(r+r) < _
    have h' : r ≤ ‖-x-x‖/16 := min_le_right _ _
    linarith
  have hh : r+‖x‖ ≤ 1+‖x‖ := add_le_add_right (min_le_left _ _) _
  exact d.product f h hr hs hh (by rwa [norm_neg])

#print axioms XuGap.LowComponent.product
#print axioms XuGap.LowComponent.opposite

end XuGap
