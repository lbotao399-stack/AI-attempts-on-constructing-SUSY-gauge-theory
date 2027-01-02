import SelectedSector.PullCovariance
import SelectedSector.PhysicalTests
import SelectedSector.CommonSpin

/-! Read the unshifted scalar at the two original ordered inputs
and the constant angular mode. Restriction and pullback commute. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 2500000

open NativeOriginalFreeSpectator947
variable {W I : Type} [AddCommGroup W] [Module ℂ W]
    {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J : Current Q bar s}
    {P : Module.End ℂ W} {T : SiteData I W}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {L : Type} [Group L] [TopologicalSpace L]
    {Z : ContinuumSector S L (Bool × W)} (N : Laws J Z.fields)
variable [MeasurableSpace L] {B : SpinKinematics Z.action} {M : Motion Z}
    (O : Orbit J M B)
variable (u : CommonSite J P T) (hp : M.a M.z = P)
attribute [local instance] sphere_compact angularHilbert_finite
variable {E V Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup Y] [Module ℂ Y]
    {b : Y →ₗ[ℂ] E} {q : E →ₗ[ℂ] V} {neutral : Submodule ℂ E} {I₀ : Labels b q bar}
    {d m k : ℕ} {tb : TensorBasis W} (w : TensorWindow tb m) (out : Fin k → W)
    {U : Submodule ℂ (NativeCanonicalCoordinates d m k)}

def ScalarRow (J : Current Q bar s) (I₀ : Labels b q bar) (neutral : Submodule ℂ E)
    (w : TensorWindow tb m) (out : Fin k → W) (z : NativeCanonicalCoordinates d m k) : Prop :=
  ∃ (c : ℂ) (v : neutral), nativeCanonicalTensorRead out w.read (1,0) s s z =
    c • J.π false J.one + I₀.now v

omit [MeasurableSpace L] [FiniteDimensional ℂ E] [FiniteDimensional ℂ V] in
theorem Laws.scalar_row (z : NativeCanonicalCoordinates d m k) :
    nativeCanonicalTensorRead (fun j => (N.equiv Z).symm (out j))
      (pullWindow (N.equiv Z) w).read (1,0) (N.phi Z) (N.phi Z) z ∈
        LinearMap.range (window N I₀ neutral) ↔ ScalarRow J I₀ neutral w out z := by
  constructor
  · rintro ⟨⟨c,v⟩,e⟩
    refine ⟨c,v,?_⟩
    have a := congrArg (N.equiv Z) e.symm
    simpa only [nativeCanonicalTensorRead,window,LinearMap.coe_mk,AddHom.coe_mk,
      pull_tensor,pullWindow.read,N.phi_read,map_add,map_smul,N.unit_read,
      LinearEquiv.apply_symm_apply] using a
  · rintro ⟨c,v,e⟩
    refine ⟨(c,v),(N.equiv Z).injective ?_⟩
    simpa only [nativeCanonicalTensorRead,window,LinearMap.coe_mk,AddHom.coe_mk,
      pull_tensor,pullWindow.read,N.phi_read,map_add,map_smul,N.unit_read,
      LinearEquiv.apply_symm_apply] using e.symm

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ V] in
theorem Orbit.common_space (spin : CommonSpin M.a M.z B.matrix tb)
    (z : NativeCanonicalCoordinates d m k) :
    z ∈ selectedSpace N O I₀ neutral d (pullWindow (N.equiv Z) w)
      (u.exterior N O hp).tests (fun j => (N.equiv Z).symm (out j)) ↔
    PhysicalCovariance M.a Z.action.positionEntry w (nativeCanonicalSlotTensor out z) ∧
      ScalarRow J I₀ neutral w out z := by
  rw [selectedSpace,Submodule.mem_inf,Submodule.mem_comap,N.scalar_row,
    compactSpace_iff,compact_iff_physical (O.law N spin)]
  exact and_congr (pull_covariance _ w out (M.pushed N) z) Iff.rfl

#print axioms XuGap.SelectedSector.ScalarRow
#print axioms XuGap.SelectedSector.Laws.scalar_row
#print axioms XuGap.SelectedSector.Orbit.common_space
end XuGap.SelectedSector
