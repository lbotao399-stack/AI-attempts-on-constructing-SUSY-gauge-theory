import XuGap.ChartDensity
import XuGap.PointCorner
import XuGap.ChartDirection

/-!
# Translation orbits are the physical matrix functions at every point
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F)
variable {f : HookFn} {v : V} {d : ℝ}

variable (v : V) (x y : H) (a : Momentum)

def MultipletChart.positionEntry (v : V) (d : ℝ) (x y : H) (a : Momentum) : ℂ :=
  ⟪x,J.transport a (C.full v d) y⟫_ℂ

theorem ContinuumSector.entry_move (i : ι) (hd : 0 ≤ d) :
    J.transport a (originOp (Z.fields.form i) d) = physicalPoint (Z.fields.form i) d a := by
  rw [Z.point_move i hd,JointSpectrum.moving,one_smul,compressed,originOp,
    physicalPoint_nested _ le_rfl]

theorem MultipletChart.position_read (hd : 0 ≤ d) :
    C.positionEntry v d x y a =
      (Z.fields.form (C.label false v)).read a
        ((J.input d).includeBand x) ((J.input d).includeBand y) +
      (Z.fields.form (C.label true v)).read a
        ((J.input d).includeBand x) ((J.input d).includeBand y) := by
  rw [positionEntry,split,map_add,ContinuousLinearMap.add_apply,inner_add_right]
  have h (p : Bool) : C.part p d v = originOp (Z.fields.form (C.label p v)) d := rfl
  rw [h,h,ContinuumSector.entry_move a _ hd,ContinuumSector.entry_move a _ hd,
    physicalPoint_element,physicalPoint_element]

theorem MultipletChart.position_integrable (hd : 0 ≤ d) (hf : HasCompactSupport f.val) :
    Integrable (fun a => (f.val a:ℂ) * C.positionEntry v d x y a) := by
  simp only [C.position_read v x y _ hd,mul_add]
  exact (Z.fields.real_integrable _ ⟨f,hf⟩ _ _).add
    (Z.fields.real_integrable _ ⟨f,hf⟩ _ _)

theorem MultipletChart.position_sample (hd : 0 ≤ d) (hf : HasCompactSupport f.val) :
    ⟪(J.input d).includeBand x,C.onHooks v f ((J.input d).includeBand y)⟫_ℂ =
      ∫ a, (f.val a:ℂ) * C.positionEntry v d x y a := by
  rw [C.onHooks_sample v hf,LinearMap.add_apply,inner_add_right]
  let u := (J.input d).includeBand x
  let w := (J.input d).includeBand y
  have r (p : Bool) :
      ⟪u,(Z.fields.smear (C.label p v) (realSpaceTest f hf)).act w⟫_ℂ =
        ∫ a, (f.val a:ℂ) * (Z.fields.form (C.label p v)).read a u w :=
    Z.fields.real_sample _ ⟨f,hf⟩ u w
  simp only [C.position_read v x y _ hd,mul_add]
  rw [r,r,integral_add (Z.fields.real_integrable (C.label false v) ⟨f,hf⟩ u w)
    (Z.fields.real_integrable (C.label true v) ⟨f,hf⟩ u w)]

#print axioms XuGap.ContinuumSector.entry_move
#print axioms XuGap.MultipletChart.position_read
#print axioms XuGap.MultipletChart.position_integrable
#print axioms XuGap.MultipletChart.position_sample

end XuGap
