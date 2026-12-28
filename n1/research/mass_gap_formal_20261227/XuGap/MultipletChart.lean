import XuGap.OriginVariation
import XuGap.SectorInterior
import XuGap.ConeCharges

/-!
# From the smeared multiplet to its actual compressed point fields

The two test labels represent the real and imaginary parts separately,
so that the adjoint equations of the real Ferrara–Zumino multiplet can
hold for each label. Only the identification of the original smeared
operators is input. Linearity and the charge actions at the origin
will follow from equality on compact tests.
-/
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}


structure MultipletChart (Z : ContinuumSector J Λ ι)
    (F : PointMultiplet Z.fields.susy V τ) where
  test : SpaceTest → τ × τ
  label : Bool → V → ι
  sample : ∀ f : SpaceTest, HasCompactSupport ⇑f → ∀ p v,
    F.smear (test f).1 p v + Complex.I • F.smear (test f).2 p v =
      (Z.fields.smear (label p v) f).act

variable (C : MultipletChart Z F)

def MultipletChart.readTest (p : Bool) (f : SpaceTest) :
    V →ₗ[ℂ] Module.End ℂ J.resolution.smooth :=
  F.smear (C.test f).1 p + Complex.I • F.smear (C.test f).2 p

theorem MultipletChart.weak (e : ℝ) (p : Bool) (v : V) :
    OriginCompression (J.input e).includeBand (fun f => C.readTest p f v)
      (originOp (Z.fields.form (C.label p v)) e) := by
  intro x y
  let u := (J.input e).includeBand x
  let w := (J.input e).includeBand y
  let k := Z.fields.form (C.label p v)
  refine ⟨fun t => k.read t u w,k.continuous _ _,(physicalPoint_element _ _ _ _ _).symm,?_⟩
  intro f hf
  rw [← Z.fields.sample (C.label p v) f hf u w]
  change ⟪u,(Z.fields.smear (C.label p v) f).act w⟫_ℂ = _
  rw [← C.sample f hf]
  rfl

def MultipletChart.part (p : Bool) (e : ℝ) : V →ₗ[ℂ] H →L[ℂ] H where
  toFun v := originOp (Z.fields.form (C.label p v)) e
  map_add' v w := (C.weak e p (v+w)).unique ((C.weak e p v).add (C.weak e p w))
    (fun f _ => map_add (C.readTest p f) _ _)
  map_smul' c v := (C.weak e p (c • v)).unique ((C.weak e p v).smul c)
    (fun f _ => map_smul (C.readTest p f) _ _)

def MultipletChart.full : V →ₗ[ℂ] ℝ → H →L[ℂ] H :=
  LinearMap.pi fun e => C.part false e + C.part true e

theorem MultipletChart.split (v : V) (e : ℝ) :
    C.full v e = C.part false e v + C.part true e v := rfl

theorem MultipletChart.absent {p : Bool} {v : V}
    (h : ∀ t, F.smear t p v = 0) (e : ℝ) : C.part p e v = 0 := by
  apply (C.weak e p v).unique (OriginCompression.empty _)
  intro f _
  simp only [MultipletChart.readTest,LinearMap.add_apply,LinearMap.smul_apply,
    h,smul_zero,add_zero]

#print axioms XuGap.MultipletChart.weak
#print axioms XuGap.MultipletChart.split
#print axioms XuGap.MultipletChart.absent

end XuGap
