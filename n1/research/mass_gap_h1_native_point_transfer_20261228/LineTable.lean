import D4Bridge.AxialTable
import D4Bridge.UpperSpin

/-! Use a single measured torus element for the four current entries and the reference fourth power. -/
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
    (par : testParity C) (det : slotDetection C) (cover : pointLabels C)
    (poly : diagonalOrbits C B)

def lineAt (F : PointMultiplet Z.fields.susy V τ) (B : SpinKinematics Z.action)
    (A : Λ →* Module.End ℂ V) (g : Λ) (t : ℂ) : Prop :=
  axialAt F B A g ∧ A g F.Bstar = (conj t)^4 • F.Bstar

theorem line_mul {A : Λ →* Module.End ℂ V} {g l : Λ} {t s : ℂ}
    (h : lineAt F B A g t) (d : lineAt F B A l s) :
    lineAt F B A (g*l) (t*s) := by
  refine ⟨axial_mul h.1 d.1,?_⟩
  rw [map_mul,Module.End.mul_apply,d.2,map_smul,h.2,smul_smul,map_mul,mul_pow,mul_comm]

def axialTable (C : MultipletChart Z F) (B : SpinKinematics Z.action) (g : Λ) : Prop :=
  ∀ i j : Fin 2, C.contravariant g (F.J i j) (F.axialState (B.row g (spinUnit i,spinUnit j)))

def lineTable (C : MultipletChart Z F) (B : SpinKinematics Z.action) (g : Λ) (t : ℂ) : Prop :=
  axialTable C B g ∧ C.contravariant g F.Bstar ((conj t)^4 • F.Bstar)

theorem read_axial {g : Λ} (h : axialTable C B g) :
    axialAt F B (pointAction par det cover) g :=
  axial_entries fun i j => action_image par det cover (h i j)

theorem read_line {g : Λ} {t : ℂ} (h : lineTable C B g t) :
    lineAt F B (pointAction par det cover) g t :=
  ⟨read_axial par det cover h.1,action_image par det cover h.2⟩

include poly in
theorem diagonal_line {g : Λ} (e : B.matrix g = torusSpin spinFrequency)
    (h : lineTable C B g spinFrequency) {l : Λ} {z : ℂ} (hz : z ≠ 0)
    (r : B.matrix l = torusSpin z) :
    lineAt F B (pointAction par det cover) l z := by
  obtain ⟨a,b⟩ := read_line par det cover h
  constructor
  · apply axial_entries
    intro i j
    rw [axial_torus r]
    apply torus_image par det cover poly e _ hz r
    have q := a (spinUnit i,spinUnit j)
    rwa [axial_units,axial_torus e] at q
  · have k (t : ℂ) : (conj t)^4 = torusWeight 0 4 t := by
      rw [torusWeight,zpow_zero,one_mul]
      exact (zpow_natCast (conj t) 4).symm
    rw [k] at b ⊢
    exact torus_image par det cover poly e b hz r

#print axioms XuGap.NativeSchwartz.lineAt
#print axioms XuGap.NativeSchwartz.line_mul
#print axioms XuGap.NativeSchwartz.axialTable
#print axioms XuGap.NativeSchwartz.lineTable
#print axioms XuGap.NativeSchwartz.read_axial
#print axioms XuGap.NativeSchwartz.read_line
#print axioms XuGap.NativeSchwartz.diagonal_line
end XuGap.NativeSchwartz
