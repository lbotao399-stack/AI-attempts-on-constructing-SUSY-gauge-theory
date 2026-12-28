import XuGap.PhysicalPoint

/-!
# Linearity of the smooth matrix elements before any energy compression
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


variable {C} {s a d b f w : V} {u v : WeylPair} {p : Bool} {r t c j : ℝ}
    {T : SpinFrame Z u v}

variable (C) (i l : J.resolution.smooth)

theorem MultipletChart.part_value (p : Bool) (s : V) :
    OriginValue (fun f => ⟪i,C.readTest p f s l⟫_ℂ)
      ((Z.fields.form (C.label p s)).read 0 i l) := by
  let A := Z.fields.form (C.label p s)
  refine ⟨fun x => A.read x i l,A.continuous _ _,rfl,?_⟩
  intro g hg
  rw [← Z.fields.sample (C.label p s) g hg i l]
  change ⟪i,(Z.fields.smear (C.label p s) g).act l⟫_ℂ = _
  rw [← C.sample g hg]
  rfl

def MultipletChart.partForm (p : Bool) : V →ₗ[ℂ] ℂ where
  toFun s := (Z.fields.form (C.label p s)).read 0 i l
  map_add' s w := by
    apply (C.part_value i l p (s+w)).eq ((C.part_value i l p s).plus (C.part_value i l p w))
    intro g _
    rw [map_add,LinearMap.add_apply,inner_add_right]
  map_smul' z s := by
    change _ = z * _
    apply (C.part_value i l p (z • s)).eq ((C.part_value i l p s).times z)
    intro g _
    rw [map_smul,LinearMap.smul_apply,inner_smul_right]

def MultipletChart.formAt : V →ₗ[ℂ] ℂ := C.partForm i l false + C.partForm i l true

theorem MultipletChart.point_scale (z : ℂ) (s : V) :
    C.point (z • s) i l = z * C.point s i l := map_smul (C.formAt i l) z s

theorem MultipletChart.point_add (s a : V) :
    C.point (s+a) i l = C.point s i l + C.point a i l := map_add (C.formAt i l) s a

#print axioms XuGap.MultipletChart.part_value
#print axioms XuGap.MultipletChart.point_scale
#print axioms XuGap.MultipletChart.point_add

end XuGap
