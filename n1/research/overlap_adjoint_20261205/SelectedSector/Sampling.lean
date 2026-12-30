import SelectedSector.Minimal
import SelectedSector.CompactRows
import XuGap.SiteData

/-! Detect the ordered physical tensor with a list of actual
spectators, directions and ordered slot inputs chosen once for all
radii. Different coordinate vectors can give the same tensor, even
after all symmetries have been imposed. -/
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

abbrev SampleIndex (I : Type) (q : ℕ) := I × UnitSphere₃ × SlotSpace q × SlotSpace q

def response (p : Separated I V) (out : Fin k → V)
    (M : Submodule ℂ (NativeCanonicalCoordinates d q k)) :
    SampleIndex I q → M →ₗ[ℂ] ℂ
  | (i,ω,x,y) => (p.eval i).comp ((tensorRead out ω x y).comp M.subtype)

def observed (L : SiteData I V) (W : TensorWindow B₀ q) (t : ℝ) : SampleIndex I q → ℂ
  | (i,ω,x,y) => L.obs i (relativeSite t ω.val) (W.restore x) (W.restore y)

def compactSpace (d : ℕ) (W : TensorWindow B₀ q) (R : PointLorentz C B)
    (p : Separated I V) (out : Fin k → V) :=
  LinearMap.ker (LinearMap.pi (compactRows d W R p out))

theorem compactSpace_iff (z : NativeCanonicalCoordinates d q k) :
    z ∈ compactSpace d W R p out ↔ CompactTensor W R (nativeCanonicalSlotTensor out z) := by
  rw [←compactRows_iff (p:=p),compactSpace,LinearMap.mem_ker]
  exact ⟨fun h i => congrFun h i,fun h => funext h⟩

theorem response_eq {z u : M} :
    (∀ i, response p out M i z = response p out M i u) ↔
      nativeCanonicalSlotTensor out z.val = nativeCanonicalSlotTensor out u.val := by
  constructor
  · intro h
    apply LinearMap.ext
    intro a
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    suffices ((nativeCanonicalSlotTensor out z.val).flip x).flip y =
        ((nativeCanonicalSlotTensor out u.val).flip x).flip y from LinearMap.congr_fun this a
    apply sphereInput_ext
    intro ω
    exact p.detects fun i => h (i,ω,x,y)
  · rintro e ⟨i,ω,x,y⟩
    exact congrArg (fun T : ModeInput d →ₗ[ℂ] SlotPairing q V =>
      p.eval i (T (sphereInput d ω) x y)) e

theorem response_continuous (z : M) (i : I) (x y : SlotSpace q) :
    Continuous (fun ω => response p out M (i,ω,x,y) z) :=
  ((p.eval i).comp (((nativeCanonicalSlotTensor out z.val).flip x).flip y)
    ).continuous_of_finiteDimensional.comp
      (continuous_const.prodMk (cartesianModes d).cont)

variable (a : Interpolation (response p out M))

theorem response_recover (z : M) :
    nativeCanonicalSlotTensor out (a.apply (fun i => response p out M i z)).val =
      nativeCanonicalSlotTensor out z.val :=
  (response_eq (p:=p)).mp (a.exact z)

theorem response_sharp (p : Separated I V) (out : Fin k → V)
    (M : Submodule ℂ (NativeCanonicalCoordinates d q k)) :
    ∃ a : Interpolation (response p out M), a.m ≤ Fintype.card (OriginalCoeffIndex d q k) ∧
      ∀ n < a.m, ∀ s : Fin n → SampleIndex I q, ∃ x : M,
        (∀ j, response p out M (s j) x = 0) ∧ nativeCanonicalSlotTensor out x.val ≠ 0 := by
  obtain ⟨a,h,e⟩ := sampling_sharp (response p out M)
  refine ⟨a,(h.trans M.finrank_le).trans (Module.finrank_pi ℂ).le,?_⟩
  intro n hn s
  obtain ⟨x,u,i,v⟩ := e n hn s
  refine ⟨x,u,fun h₀ => v ?_⟩
  simpa only [map_zero] using (response_eq (p:=p) (out:=out) (z:=x) (u:=0)).mpr
    (by rw [h₀,Submodule.coe_zero,map_zero]) i

#print axioms XuGap.SelectedSector.SampleIndex
#print axioms XuGap.SelectedSector.response
#print axioms XuGap.SelectedSector.observed
#print axioms XuGap.SelectedSector.compactSpace
#print axioms XuGap.SelectedSector.compactSpace_iff
#print axioms XuGap.SelectedSector.response_eq
#print axioms XuGap.SelectedSector.response_continuous
#print axioms XuGap.SelectedSector.response_recover
#print axioms XuGap.SelectedSector.response_sharp
end XuGap.SelectedSector
