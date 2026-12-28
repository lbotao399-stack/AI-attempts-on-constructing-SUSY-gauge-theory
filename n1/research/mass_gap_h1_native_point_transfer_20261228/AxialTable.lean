import D4Bridge.TorusImage

/-! Axial covariance at one group element consists of four current measurements. Diagonal action has integral two-index weights. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}

def axialAt (F : PointMultiplet Z.fields.susy V τ) (B : SpinKinematics Z.action)
    (A : Λ →* Module.End ℂ V) (g : Λ) : Prop :=
  ∀ x, A g (F.axialState x) = F.axialState (B.row g x)

omit [MeasurableSpace Λ] in
theorem axial_units (i j : Fin 2) :
    F.axialState (spinUnit i,spinUnit j) = F.J i j := by
  rw [PointMultiplet.axialState,PointMultiplet.axialForm,spinColumn_unit,spinColumn_unit]
  rfl

variable {A : Λ →* Module.End ℂ V} {g l : Λ}

theorem axial_mul (a : axialAt F B A g) (b : axialAt F B A l) :
    axialAt F B A (g*l) := by
  intro x
  rw [map_mul,Module.End.mul_apply,b x,a,B.row_mul]

theorem axial_entries (a : ∀ i j, A g (F.J i j) =
    F.axialState (B.row g (spinUnit i,spinUnit j))) : axialAt F B A g := by
  rintro ⟨x,y⟩
  have de (t : WeylPair) : t = t 0 • spinUnit 0 + t 1 • spinUnit 1 := by
    ext i
    fin_cases i <;> simp [spinUnit,Pi.single_apply]
  rw [de x,de y]
  simp only [SpinKinematics.row,PointMultiplet.axialState,map_add,map_smul,
    LinearMap.smul_apply,LinearMap.add_apply]
  have d (i j : Fin 2) : A g (F.axialForm LinearMap.id (spinUnit i) (spinUnit j)) =
      F.axialForm LinearMap.id (B.matrix g (spinUnit i)) (dottedMap (B.matrix g) (spinUnit j)) :=
    (congrArg (A g) (axial_units (F:=F) i j)).trans (a i j)
  simp only [d]

theorem axial_torus {t : ℂ} (e : B.matrix g = torusSpin t) (i j : Fin 2) :
    F.axialState (B.row g (spinUnit i,spinUnit j)) =
      torusWeight (torusSign i) (torusSign j) t • F.J i j := by
  rw [SpinKinematics.row,dottedMap_unit,e,torus_spin,torus_spin]
  have h : conj (t ^ torusSign j • spinUnit j) =
      (conj t)^torusSign j • spinUnit j := by
    ext k
    by_cases a : k = j <;> simp [spinUnit, Pi.single_apply,a]
  rw [h]
  simp only [PointMultiplet.axialState,map_smul,LinearMap.smul_apply,smul_smul,
    torusWeight,PointMultiplet.axialForm,spinColumn_unit,LinearMap.id_apply,mul_comm]

#print axioms XuGap.NativeSchwartz.axialAt
#print axioms XuGap.NativeSchwartz.axial_units
#print axioms XuGap.NativeSchwartz.axial_mul
#print axioms XuGap.NativeSchwartz.axial_entries
#print axioms XuGap.NativeSchwartz.axial_torus
end XuGap.NativeSchwartz
