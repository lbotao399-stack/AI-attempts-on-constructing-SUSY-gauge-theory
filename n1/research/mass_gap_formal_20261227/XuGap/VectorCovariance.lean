import XuGap.MomentumAction

/-!
# Transformation of one vacuum leg

For a field at a point, covariance of the continuous sesquilinear
form suffices. The proof tests the transformed vector on the lower
band and uses a larger cutoff on the preimage of that band.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}

    {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {μ : Measure Momentum}

variable (C : MultipletChart Z F)

def MultipletChart.point (v : V) (a b : J.resolution.smooth) :=
  (Z.fields.form (C.label false v)).read 0 a b +
  (Z.fields.form (C.label true v)).read 0 a b

theorem MultipletChart.vacuum_entry {e : ℝ} (he : 0 ≤ e) (v : V) (x : H) :
    ⟪x,C.vacuumVector e v⟫_ℂ =
    C.point v ((J.input e).includeBand x) Z.fields.vacuum := by
  have h (p : Bool) : C.part p e v = physicalPoint (Z.fields.form (C.label p v)) e 0 := rfl
  have hv : (J.input e).includeBand Z.fields.vacuum = Z.fields.vacuum :=
    Subtype.ext (J.cut_ground Z.ground he)
  change ⟪x,C.full v e Z.fields.vacuum⟫_ℂ = _
  rw [C.split,h,h,ContinuousLinearMap.add_apply,inner_add_right,
    physicalPoint_element,physicalPoint_element,hv]
  rfl

def MultipletChart.contravariant (g : Λ) (v w : V) : Prop :=
  ∀ a b, C.point v a b =
    C.point w (Z.action.transform g a) (Z.action.transform g b)

theorem MultipletChart.covariant_vacuum {g : Λ} {v w : V} (h : C.contravariant g v w)
    {e K : ℝ} (he : 0 ≤ e) (hk : 0 ≤ K)
    (ha : EnergyLipschitz (Z.action.momentum g⁻¹) K) :
    J.cut e ((Z.action.motion g).W (C.vacuumVector (K*e) v)) = C.vacuumVector e w := by
  apply ext_inner_left ℂ
  intro x
  let y := (Z.action.motion g⁻¹).W (J.cut e x)
  have hy : (Z.action.motion g).W y = J.cut e x :=
    Z.action.motion_inverse g _
  have hu : Z.action.transform g ((J.input (K*e)).includeBand y) =
      (J.input e).includeBand x := by
    apply Subtype.ext
    change (Z.action.motion g).W (J.cut (K*e) y) = J.cut e x
    rw [show J.cut (K*e) y = y from Z.action.energy_image _ ha hk x,hy]
  have ho : Z.action.transform g Z.fields.vacuum = Z.fields.vacuum :=
    Subtype.ext (Z.fixed g)
  rw [← (J.cut_band _).hermitian,← hy,(Z.action.motion g).W.inner_map_map,
    C.vacuum_entry (mul_nonneg hk he),C.vacuum_entry he,h,hu,ho]

#print axioms XuGap.MultipletChart.vacuum_entry
#print axioms XuGap.MultipletChart.covariant_vacuum

end XuGap
