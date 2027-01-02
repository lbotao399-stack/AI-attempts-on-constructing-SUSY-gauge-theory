import SelectedSector.Reconstruction
import SelectedSector.MeasuredDecay
import EnergyPair.RegulatedSurface

/-! A second table can be used to test the energy estimates. Only
the fixed equal-time directions of the scalar measurements are
required on that side. The two angular spaces, radial coefficients
and truncation lengths may differ. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {P : PointParity R} {B₀ : TensorBasis V}
attribute [local instance] sphere_compact angularHilbert_finite
variable {d q k : ℕ} {W : TensorWindow B₀ q}
    {A : PointRotation (F.rightHook.q (spinUnit 1))}
variable {I : Type} {p : Separated I V} {out : Fin k → V}
    {M : Submodule ℂ (NativeCanonicalCoordinates d q k)}
    {L : SiteData I V}

variable (a : Interpolation (response p out (compactSpace d W R p out)))
    (law : TensorLaw P B₀) (hA : A.act = B₀.axis diagonalRate) (hs : R.act B.central = P.sign)
    (L : SiteData I V)
variable {α : Type} {ρ : SphereLaw} {G : SphereFlows α}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U : AngleModes ρ G E} {O : SlotTable E V q}

def synthesis (O : SlotTable E V q) (u : ℂ × E) (x y : SlotSpace q) :
    (Fin O.n → ℂ) →ₗ[ℂ] V where
  toFun z := ∑ j, z j • O.op j u x y
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c x := by simp [smul_smul,Finset.smul_sum]

def Equator (p : Separated I V) (L : SiteData I V) (W : TensorWindow B₀ q)
    (U : AngleModes ρ G E) (O : SlotTable E V q) : Prop :=
  ∀ ω : UnitSphere₃, ω.val 0 = 0 → ∀ (x y : SlotSpace q) (i : I), PowerError (fun t =>
    observed L W t (i,ω,x,y) -
      p.eval i (synthesis O (1,U.eval ω) x y (fun j => O.c j t)))

variable {L}
theorem AngularTests.changes (h : AngularTests p L W out (compactSpace d W R p out))
    (e : Equator p L W U O) :
    Changes C U (O.extend W.read) (cartesianModes d) (reconstructed a law hA hs L) := by
  intro ω hw v w
  let x := W.read v
  let y := W.read w
  simp_rw [reconstructed_value,← nativeCanonicalSlotTensor_read]
  exact measured_change C p (synthesis O (1,U.eval ω) x y) (fun t j => O.c j t)
    (tensorRead out ω x y) (fun t => (sampled a L W t).val)
    (fun i t => observed L W t (i,ω,x,y)) (e ω hw x y)
    (fun i => (h.fits a).path i x y (fun _ => ω))

variable {Y : SpecialTensor R} {s : V}
    {κ : Type*} {l : Filter κ} [l.NeBot] {T : EnergyPair.Tables κ V ι}

theorem AngularTests.surface (h : AngularTests p L W out (compactSpace d W R p out))
    (e : Equator p L W U O)
    (reg : EnergyPair.Registered Y s l T)
    (en : EnergyPair.FiniteSurface Y U (O.extend W.read) s l T) :
    SurfaceRemainders Y (cartesianModes d) (reconstructed a law hA hs L) s :=
  (h.changes a law hA hs e).surface
    ((EnergyPair.registered_iff U (O.extend W.read) Y s reg).mp en)
    (reconstructed_integrable a law hA hs L)

#print axioms XuGap.SelectedSector.synthesis
#print axioms XuGap.SelectedSector.Equator
#print axioms XuGap.SelectedSector.AngularTests.changes
#print axioms XuGap.SelectedSector.AngularTests.surface
end XuGap.SelectedSector
