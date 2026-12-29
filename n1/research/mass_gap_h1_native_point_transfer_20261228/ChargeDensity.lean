import D4Bridge.TaggedCharge

/-! An equality between the rotated and unrotated charges extends from the cyclic word space using the two adjoints on the original core. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι}

def moveCore (L : LorentzAction J Λ) (g : Λ) : Module.End ℂ J.resolution.smooth where
  toFun x := L.transform g x
  map_add' x y := Subtype.ext (map_add (L.motion g).W (x:H) (y:H))
  map_smul' c x := Subtype.ext (map_smul (L.motion g).W c (x:H))

variable (Y : ContinuumSector J Λ ι)

theorem core_spin_pair (u : WeylPair) (x y : J.resolution.smooth) :
    ⟪Y.coreQ u x,y⟫_ℂ = ⟪x,Y.coreBar u y⟫_ℂ := by
  simp only [ContinuumSector.coreQ,ContinuumSector.coreBar,spinEval,LinearMap.add_apply,
    LinearMap.smul_apply,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    Y.fields.susy.adj,Pi.star_apply,starRingEnd_apply]

theorem rotated_input (g : Λ) (x y : J.resolution.smooth) :
    ⟪Y.action.transform g x,y⟫_ℂ = ⟪x,Y.action.transform g⁻¹ y⟫_ℂ := by
  have h := Y.action.transform_inner g x (Y.action.transform g⁻¹ y)
  rwa [Y.action.transform_inv] at h

theorem generated_detects (x y : J.resolution.smooth)
    (h : ∀ z ∈ Y.fields.generated, ⟪z,x⟫_ℂ = ⟪z,y⟫_ℂ) : x = y := by
  have he : (fun z : H => ⟪z,(x:H)⟫_ℂ) = fun z : H => ⟪z,(y:H)⟫_ℂ := by
    apply Continuous.ext_on (Y.fields.cyclic_hilbert Y.cyclic)
      (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
    rintro _ ⟨z,hz,rfl⟩
    exact h z hz
  apply Subtype.ext
  exact ext_inner_left ℂ (fun v => congrFun he v)

theorem rotated_charge_extend (g : Λ) (u : WeylPair) (i : Fin 2)
    (h : ∀ v ∈ Y.fields.generated,
      Y.coreQ u (Y.action.transform g v) = Y.action.transform g (Y.fields.susy.Q i v))
    (x : J.resolution.smooth) :
    Y.coreQ u (Y.action.transform g x) = Y.action.transform g (Y.fields.susy.Q i x) := by
  have dual (v y : J.resolution.smooth) :
      ⟪Y.coreQ u (Y.action.transform g v),y⟫_ℂ =
        ⟪v,Y.action.transform g⁻¹ (Y.coreBar u y)⟫_ℂ := by
    rw [core_spin_pair,rotated_input]
  have adj (v y : J.resolution.smooth) :
      ⟪Y.action.transform g (Y.fields.susy.Q i v),y⟫_ℂ =
        ⟪v,Y.fields.susy.bar i (Y.action.transform g⁻¹ y)⟫_ℂ := by
    rw [rotated_input,Y.fields.susy.adj]
  apply ext_inner_right ℂ
  intro y
  rw [dual,adj]
  have e : Y.action.transform g⁻¹ (Y.coreBar u y) =
      Y.fields.susy.bar i (Y.action.transform g⁻¹ y) := by
    apply generated_detects Y
    intro v hv
    rw [← dual,← adj,h v hv]
  rw [e]

#print axioms XuGap.NativeSchwartz.moveCore
#print axioms XuGap.NativeSchwartz.core_spin_pair
#print axioms XuGap.NativeSchwartz.rotated_input
#print axioms XuGap.NativeSchwartz.generated_detects
#print axioms XuGap.NativeSchwartz.rotated_charge_extend
end XuGap.NativeSchwartz
