import SelectedSector.FluxLimit
import XuGap.NativeOriginalB7ReferencePacket948

/-! Finite radii use the literal Cartesian stress. Only its measured
rotation moment must converge, for each centre and each spectator.
The charge and integration by parts still act on the physical seeds. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1800000

open NativeSchwartz NativeOriginalB7PhysicalAnnulus947 NativeOriginalB7ShellQuotient947
open scoped Classical SchwartzMap FourierTransform
set_option synthInstance.maxHeartbeats 250000
variable {V τ H Λ ι I : Type} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    (P : PointParity R) (A₀ : SiteData I V) (P₀ : Separated I V)
variable (s : ℕ → ℝ) (pos : ∀ n,0<s n)
local instance chosenShapeAdd : AddCommGroup AnnularShape :=
  Submodule.addCommGroup (R:=ℂ) (M:=SmoothFour) fixedAnnulus
local instance chosenShapeMod : Module ℂ AnnularShape :=
  Submodule.module (R:=ℂ) (M:=SmoothFour) fixedAnnulus
local instance chosenFamilyAdd : AddCommGroup (PhysicalShapeFamily s) :=
  Submodule.addCommGroup (R:=ℂ) (M:=ℕ → AnnularShape) (PhysicalShapeFamily s)
local instance chosenFamilyMod : Module ℂ (PhysicalShapeFamily s) :=
  Submodule.module (R:=ℂ) (M:=ℕ → AnnularShape) (PhysicalShapeFamily s)
variable (d : A₀.positionLaw (fun j=>F.vectorEnd (euclidAxis j)))
    (hs : Tendsto s atTop (𝓝 0))
    (W : SiteWard P₀ A₀ (F.bar 1) P.sign)
    (tb : TensorBasis V) (κ : ℝ) (hk : κ≠0)
    (ward : ∀ O i, Tendsto (fun n =>
      nativeMeasuredMomentG (annularMeasurement A₀ s O) (fzStress F κ) n i)
      atTop (𝓝 (P₀.eval i (Complex.I • tb.axis diagonalRate O))))
    (fit : ∀ k : ℤ, ∀ (h : AnnularShape) (v y : V),
      ∃ (E : Submodule ℂ V) (_ : FiniteDimensional ℂ E) (Y : ℕ → E),
        ∀ i, Tendsto (fun n => nativePhysicalRead A₀ s n
          (familyCutoffJet (fun n => (s n : ℂ)) k h) v y i - P₀.eval i (Y n)) atTop (𝓝 0))

include hk ward in
omit [MeasurableSpace Λ] in
theorem moment_limit (O : V) (i : I) :
    Tendsto (fun n => F.fields.flux annularCartan (annularMeasurement A₀ s O) n i) atTop
      (𝓝 (P₀.eval i ((-2*Complex.I*κ:ℂ) • tb.axis diagonalRate O))) := by
  have h := physical_flux F annularCartan (annularMeasurement A₀ s O) hk
  rw [nativeMeasuredStress_spinFlux _ _ (fz_symmetric F κ)] at h
  rw [←h]
  have e := ((ward O i).const_mul (2*Complex.I)).const_mul (Complex.I*κ)
  simp only [Pi.smul_apply,smul_eq_mul,map_smul] at e ⊢
  convert e using 2
  ring_nf
  simp [Complex.I_sq]

def moment_packet (law : TensorLaw P tb) (D : Extraction) :
    NativeMeasuredReferencePacket (I:=I) P tb (physicalFamilyRotationTests s pos)
      (shellPhi F.fields (physicalFamilyRotationTests s pos)) where
  shell := extractedShell F.fields (physicalFamilyRotationTests s pos) (nativePhysicalRead A₀ s)
    (nativePhysicalIBP_literal A₀ s pos d) P.sign (tb.axis diagonalRate)
    nativePhysicalQ_comm (nativePhysicalSign_comm P) (nativePhysicalPointEval P₀)
    (nativePhysicalPointEval_injective P₀) W.move _ (nativeMeasuredStressWard_nonzero hk)
    (fun y i => W.one i y) (nativePhysicalRead_ward A₀ s W pos hs)
    (fun O i => (moment_limit A₀ P₀ s tb κ hk ward O i).congr' (Eventually.of_forall
      fun n => (nativePhysicalRead_flux F A₀ s pos n O i).symm))
    (nativePhysicalRead_familyFit A₀ s P₀ fit) D
  law := law
  cartan := nativeMeasuredCartan s pos
  rotation := rfl

theorem moment_packet_read (law : TensorLaw P tb) (D : Extraction)
    (n : ℕ) (h : PhysicalShapeFamily s) (v O : V) (i : I) :
    (moment_packet P A₀ P₀ s pos d hs W tb κ hk ward fit law D).shell.probe n
        (shellPhi F.fields (physicalFamilyRotationTests s pos) h v) O i =
      D.eval (fun j => annularMeasurement A₀ s O (h.val j) v j i) := by
  change D.eval (fun j => shellReading F.fields (physicalFamilyRotationTests s pos)
      (nativePhysicalRead A₀ s j) (nativePhysicalIBP_literal A₀ s pos d j)
      (shellPhi F.fields (physicalFamilyRotationTests s pos) h v) O i) = _
  simp only [shellReading_phi,nativePhysicalRead_apply]

#print axioms XuGap.SelectedSector.moment_limit
#print axioms XuGap.SelectedSector.moment_packet
#print axioms XuGap.SelectedSector.moment_packet_read
end XuGap.SelectedSector
