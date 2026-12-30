import SelectedSector.SamplingRadius
import SelectedSector.Paths
import SelectedSector.Consistency

/-! Scalar tests on the original ordered pair, with no guessed
coefficient functions. Test a relation valid on the entire fixed
model space. Only one minimizing list of physical readings will be
used, and its multipliers are themselves angular polynomials. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {V : Type} [AddCommGroup V] [Module ℂ V] {B₀ : TensorBasis V}
    {d q k : ℕ} {W : TensorWindow B₀ q}
attribute [local instance] sphere_compact angularHilbert_finite
variable {I : Type} {p : Separated I V} {out : Fin k → V}
    {M : Submodule ℂ (NativeCanonicalCoordinates d q k)}
    {L : SiteData I V}

def AngularTests (p : Separated I V) (L : SiteData I V) (W : TensorWindow B₀ q)
    (out : Fin k → V) (M : Submodule ℂ (NativeCanonicalCoordinates d q k)) : Prop :=
  ∀ i (x y : Fin q) (m : ℕ) (s : Fin m → SampleIndex I q) (c : Fin m → AngleTest),
    (∀ z : M, ∀ ω, response p out M (i,ω,slotUnit x,slotUnit y) z =
      ∑ j, c j ω * response p out M (s j) z) →
    ∀ γ : ℝ → UnitSphere₃, PowerError (fun t =>
      observed L W t (i,γ t,slotUnit x,slotUnit y) - ∑ j, c j (γ t) * observed L W t (s j))

variable (a : Interpolation (response p out M))

def multipliers (i : I) (x y : SlotSpace q) (j : Fin a.m) : AngleTest :=
  ⟨fun ω => response p out M (i,ω,x,y) (a.read (Pi.basisFun ℂ _ j)),
    response_continuous _ _ _ _⟩

theorem reconstruct (i : I) (x y : SlotSpace q) (ω : UnitSphere₃) (u : SampleIndex I q → ℂ) :
    response p out M (i,ω,x,y) (a.apply u) =
      ∑ j, multipliers a i x y j ω * u (a.pick j) := by
  rw [a.linear]
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

theorem local_identity (i : I) (x y : SlotSpace q) (z : M) (ω : UnitSphere₃) :
    response p out M (i,ω,x,y) z =
      ∑ j, multipliers a i x y j ω * response p out M (a.pick j) z :=
  (a.exact z _).symm.trans (reconstruct a i x y ω _)

def residue (L : SiteData I V) (W : TensorWindow B₀ q) (i : I)
    (t : ℝ) (ω : UnitSphere₃) : SlotPairing q ℂ :=
  let F := L.obs i (relativeSite t ω.val)
  let T := nativeCanonicalSlotTensor out (sampled a L W t).val (sphereInput d ω)
  ((F.comp W.restore).flip.comp W.restore).flip -
    T.compr₂ (p.eval i)

variable (h : AngularTests p L W out M)

include h in
theorem AngularTests.unit (i : I) (x y : Fin q) (γ : ℝ → UnitSphere₃) :
    PowerError (fun t => residue a L W i t (γ t) (slotUnit x) (slotUnit y)) := by
  apply (h i x y a.m a.pick _ (local_identity a i (slotUnit x) (slotUnit y)) γ).congr
  filter_upwards [sampled_tail a L W] with t ht
  rw [←reconstruct]
  change _ = observed L W t (i,γ t,slotUnit x,slotUnit y) -
    response p out M (i,γ t,slotUnit x,slotUnit y) (sampled a L W t)
  rw [ht]

#print axioms XuGap.SelectedSector.AngularTests
#print axioms XuGap.SelectedSector.multipliers
#print axioms XuGap.SelectedSector.reconstruct
#print axioms XuGap.SelectedSector.local_identity
#print axioms XuGap.SelectedSector.residue
#print axioms XuGap.SelectedSector.AngularTests.unit
end XuGap.SelectedSector
