import XuGap.InnerSlices
import XuGap.LowCharge
import XuGap.LowComponentsPair

/-!
# Tracking the half power in the two terms of the graded product rule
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

variable {C} {p q : Bool} {u : WeylPair} {v w : V} {Δ Γ E K : ℝ}
    (d : LowComponent C p v Δ) (hu : spinRay u 0 = 1)

omit [CompleteSpace H] in
theorem bandAct_scale (z : ℂ) (Q D : H →L[ℂ] H) (p : Bool) :
    bandAct (z • Q) p D = z • bandAct Q p D := by
  change rotatedAction (z • Q) p D = z • rotatedAction Q p D
  rw [rotatedAction,rotatedAction,LinearMap.smul_apply,LinearMap.smul_apply,
    gradedAction_scalar,smul_comm]

theorem units_half (e : GapScale) (Δ : ℝ) :
    (↑(((e:ℝ)⁻¹)^(Δ+1/2)) : ℂ) =
      (↑(((e:ℝ)⁻¹)^Δ) : ℂ) * rootScale e := by
  rw [Real.rpow_add (inv_pos.mpr e.property.1),← Real.sqrt_eq_rpow,Complex.ofReal_mul,rootScale]

omit [CompleteSpace H] in
theorem charge_split (Q A B D : H →L[ℂ] H) (p : Bool) (Δ Γ : ℝ)
    (h : bandAct Q false D = A + if p then -B else B) :
    (↑(((e:ℝ)⁻¹)^(Δ+1/2+Γ)) : ℂ) • A +
      (if p then (-1:ℂ) else 1) • ((↑(((e:ℝ)⁻¹)^(Δ+(Γ+1/2))) : ℂ) • B) =
    bandAct (rootScale e • Q) false ((↑(((e:ℝ)⁻¹)^(Δ+Γ)) : ℂ) • D) := by
  rw [map_smul,bandAct_scale,h,smul_smul _ (rootScale e),← units_half,
    show Δ+1/2+Γ = Δ+Γ+1/2 by ring,← add_assoc Δ Γ (1/2)]
  cases p <;> simp only [Bool.false_eq_true,if_true,if_false,one_smul,neg_one_smul,
    smul_add,smul_neg]

def MultipletChart.scaledPair (C : MultipletChart Z F) (x : Spatial) (v w : V) (Δ : ℝ) (e : GapScale) :=
  magnify Δ (C.linePair physicalUnit x (-x) v w (e:ℝ)⁻¹) e

theorem MultipletChart.scaledPair_eq (C : MultipletChart Z F)
    (hv : SingleParity F p v) (hw : SingleParity F q w)
    (k : x ≠ -x) (Δ c : ℝ) : C.scaledPair x v w Δ e c =
    (↑(((e:ℝ)⁻¹)^Δ) : ℂ) • C.pair e k v w c := by
  rw [C.pair_line e k hv hw]
  rfl

#print axioms XuGap.bandAct_scale
#print axioms XuGap.units_half
#print axioms XuGap.charge_split
#print axioms XuGap.MultipletChart.scaledPair_eq

end XuGap
