import SelectedSector.Orders
import SelectedSector.PointWilson
import SelectedSector.Normalize

/-! The observed annular moment uses the original mixed current,
not a new stress. Both extractions act on one sequence of radii. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

open NativeSchwartz NativeOriginalB7PhysicalAnnulus947 NativeOriginalB7ShellQuotient947
open scoped Classical SchwartzMap FourierTransform
set_option synthInstance.maxHeartbeats 250000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}
variable {W L : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
variable {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J : Current Q bar s}
    {Z : ContinuumSector S L (Bool × W)}
variable [MeasurableSpace L] {B : SpinKinematics Z.action} {M : Motion Z}
variable {N : Laws J Z.fields} {O : Orbit J M B}
variable {T : Type} {p : Separated T (N.Space Z)} {L₀ : SiteData T (N.Space Z)}
    {tb : TensorBasis (N.Space Z)} {r : ℕ → ℝ}
local instance appliedShapeAdd : AddCommGroup AnnularShape :=
  Submodule.addCommGroup (R:=ℂ) (M:=SmoothFour) fixedAnnulus
local instance appliedShapeMod : Module ℂ AnnularShape :=
  Submodule.module (R:=ℂ) (M:=SmoothFour) fixedAnnulus
local instance appliedFamilyAdd : AddCommGroup (PhysicalShapeFamily r) :=
  Submodule.addCommGroup (R:=ℂ) (M:=ℕ → AnnularShape) (PhysicalShapeFamily r)
local instance appliedFamilyMod : Module ℂ (PhysicalShapeFamily r) :=
  Submodule.module (R:=ℂ) (M:=ℕ → AnnularShape) (PhysicalShapeFamily r)

theorem radial_infinity (pos : ∀ n, 0 < r n) (h : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => -Real.log (r n)) atTop atTop := by
  refine tendsto_atTop.2 (fun b => ?_)
  filter_upwards [h.eventually (gt_mem_nhds (Real.exp_pos (-b)))] with n hn
  exact le_of_lt (lt_neg.mpr ((Real.log_lt_iff_lt_exp (pos n)).mpr hn))

structure Annulus (N : Laws J Z.fields) (O : Orbit J M B) (tb : TensorBasis (N.Space Z))
    (p : Separated T (N.Space Z)) (L₀ : SiteData T (N.Space Z)) (r : ℕ → ℝ) : Prop where
  positive : ∀ n, 0 < r n
  small : Tendsto r atTop (𝓝 0)
  law : TensorLaw (O.parity N) tb
  orders : ShellOrders L₀ p r
  moment : ∀ v i, Tendsto (fun n =>
    nativeMeasuredMomentG (annularMeasurement L₀ r v)
      (actualPullSpinStress (N.equiv Z) J.stress) n i)
    atTop (𝓝 (p.eval i (Complex.I • tb.axis diagonalRate v)))

variable (h : Annulus N O tb p L₀ r) (w : SeparatedTests (O.parity N) p L₀)
    (D : Extraction)

def Annulus.packet :
    NativeMeasuredReferencePacket (I:=T) (O.parity N) tb
      (physicalFamilyRotationTests r h.positive)
      (shellPhi (N.fields Z).fields (physicalFamilyRotationTests r h.positive)) :=
  moment_packet (O.parity N) L₀ p r h.positive w.position h.small (w.dotted 1) tb 2
    (by norm_num) (by rw [N.fz Z]; exact h.moment) (h.orders.fit h.positive h.small) h.law D

def Annulus.part : FinitePart :=
  D.part (fun n => -Real.log (r n)) (radial_infinity h.positive h.small)

theorem Annulus.measured
    (n : ℕ) (f : PhysicalShapeFamily r) (v x : N.Space Z) (i : T) :
    (h.packet w D).shell.probe n
        (shellPhi (N.fields Z).fields (physicalFamilyRotationTests r h.positive) f v) x i =
      D.eval (fun j => annularMeasurement L₀ r x (f.val j) v j i) :=
  moment_packet_read (O.parity N) L₀ p r h.positive w.position h.small (w.dotted 1)
    tb 2 (by norm_num) (by rw [N.fz Z]; exact h.moment) (h.orders.fit h.positive h.small)
    h.law D n f v x i

#print axioms XuGap.SelectedSector.radial_infinity
#print axioms XuGap.SelectedSector.Annulus
#print axioms XuGap.SelectedSector.Annulus.packet
#print axioms XuGap.SelectedSector.Annulus.part
#print axioms XuGap.SelectedSector.Annulus.measured
end XuGap.SelectedSector
