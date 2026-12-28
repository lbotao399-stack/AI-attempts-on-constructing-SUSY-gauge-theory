import XuGap.DensityCovariance

/-!
# The axial field transforms as a four-vector

The group here is the spin lift of the physical Lorentz group. The
two spin indices of a vector receive conjugate matrices. The covariance
assumption refers to the original point forms on smooth vectors.
-/
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}

variable [MeasurableSpace Λ]

structure SpinKinematics (A : LorentzAction J Λ) where
  matrix : Λ →* Module.End ℂ WeylPair
  proper : ∀ g, unitSpin (matrix g)
  full : ∀ M, unitSpin M → ∃ g, matrix g = M
  rowMeas : ∀ u : WeylPair, Measurable fun g => matrix g u
  momMeas : Measurable fun x : Λ × Momentum => A.onMomenta x.1 x.2
  dual : ∀ g k u z,
    momentumPair (A.onMomenta g k) (matrix g u) (dottedMap (matrix g) z) =
      momentumPair k u z

variable {A : LorentzAction J Λ} (B : SpinKinematics A)

def SpinKinematics.row (g : Λ) (v : WeylPair × WeylPair) :=
  (B.matrix g v.1,dottedMap (B.matrix g) v.2)

omit [CompleteSpace H] in
theorem SpinKinematics.row_one (v : WeylPair × WeylPair) : B.row 1 v = v := by
  simp [row,dottedMap]

omit [CompleteSpace H] in
theorem SpinKinematics.row_mul (g h : Λ) (v : WeylPair × WeylPair) :
    B.row (g*h) v = B.row g (B.row h v) := by
  simp [row,dottedMap,Module.End.mul_apply]

omit [CompleteSpace H] in
theorem SpinKinematics.row_continuous (g : Λ) : Continuous (B.row g) :=
  ((B.matrix g).continuous_of_finiteDimensional.comp continuous_fst).prodMk
    ((dottedMap (B.matrix g)).continuous_of_finiteDimensional.comp continuous_snd)

omit [CompleteSpace H] in
theorem SpinKinematics.row_measurable (v : WeylPair × WeylPair) :
    Measurable fun g => B.row g v :=
  (B.rowMeas v.1).prodMk ((show Continuous (fun z : WeylPair => conj z) from continuous_star).measurable.comp
    (B.rowMeas (conj v.2)))

def PointMultiplet.axialState (F : PointMultiplet Z.fields.susy V τ)
    (v : WeylPair × WeylPair) : V :=
  F.axialForm LinearMap.id v.1 v.2

omit [MeasurableSpace Λ] in
theorem PointMultiplet.axialState_map (F : PointMultiplet Z.fields.susy V τ)
    {Y : Type} [AddCommGroup Y] [Module ℂ Y] (L : V →ₗ[ℂ] Y)
    (v : WeylPair × WeylPair) :
    L (F.axialState v) = F.axialForm L v.1 v.2 := by
  simp only [axialState,axialForm,spinColumn,LinearMap.coe_mk,AddHom.coe_mk,spinEval,
    LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,map_add,map_smul]

def MultipletChart.axialCovariance (C : MultipletChart Z F)
    (B : SpinKinematics Z.action) : Prop :=
  ∀ g v, C.contravariant g (F.axialState v) (F.axialState (B.row g v))

#print axioms XuGap.SpinKinematics.row_one
#print axioms XuGap.SpinKinematics.row_mul
#print axioms XuGap.SpinKinematics.row_continuous
#print axioms XuGap.SpinKinematics.row_measurable
#print axioms XuGap.PointMultiplet.axialState_map

end XuGap
