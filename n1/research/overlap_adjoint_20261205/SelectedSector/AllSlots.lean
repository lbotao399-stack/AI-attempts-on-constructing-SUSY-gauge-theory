import SelectedSector.AngularTests

/-! Recover the uniform-in-angle estimate on all restored inputs
from the q by q table of ordered components. The spectator remains
fixed. No common rate across spectator supports is needed. -/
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

variable (a : Interpolation (response p out M)) (h : AngularTests p L W out M)

theorem residue_read (i : I) (x y : SlotSpace q) (t : ℝ) (ω : UnitSphere₃) :
    residue a L W i t ω x y =
      L.obs i (relativeSite t ω.val) (W.restore x) (W.restore y) -
      response p out M (i,ω,x,y) (sampled a L W t) := rfl

include h in
theorem AngularTests.slots (i : I) (x y : SlotSpace q) (γ : ℝ → UnitSphere₃) :
    PowerError (fun t => residue a L W i t (γ t) x y) := by
  simp_rw [slotPairs_self (residue a L W i _ _) x y]
  unfold slotPairs
  refine PowerError.finset Finset.univ (z:=fun j t =>
    ∑ k, x j • y k • residue a L W i t (γ t) (slotUnit j) (slotUnit k)) fun j => ?_
  refine PowerError.finset Finset.univ (z:=fun k t =>
    x j • y k • residue a L W i t (γ t) (slotUnit j) (slotUnit k)) fun k => ?_
  apply (h.unit a i j k γ).control (mul_nonneg (norm_nonneg (x j)) (norm_nonneg (y k)))
  intro t
  rw [norm_smul,norm_smul,mul_assoc]

include h in
theorem AngularTests.uniform (i : I) (x y : SlotSpace q) :
    ∃ b δ : ℝ, 0 ≤ b ∧ 0 < δ ∧ ∀ᶠ t in atTop, ∀ ω : UnitSphere₃,
      ‖L.obs i (relativeSite t ω.val) (W.restore x) (W.restore y) -
        p.eval i (((originalCoefficientTable out (coefficients a L W)).extend W.read).value
          (W.restore x) (W.restore y) (sphereInput d ω) t)‖ ≤ b * Real.exp (-δ*t) := by
  have e : ∀ᶠ t in atTop, Continuous (fun ω => residue a L W i t ω x y) := by
    filter_upwards [eventually_radial (L.pos i)] with t ht
    simp_rw [residue_read]
    exact (L.continuous_shell i ht _ _).sub (response_continuous _ _ _ _)
  letI : Nonempty UnitSphere₃ := ⟨timePole⟩
  obtain ⟨b,δ,hb,hδ,u⟩ := (uniform_paths e).mp (h.slots a i x y)
  refine ⟨b,δ,hb,hδ,?_⟩
  filter_upwards [u] with t ht ω
  rw [coefficients_read]
  exact ht ω

#print axioms XuGap.SelectedSector.residue_read
#print axioms XuGap.SelectedSector.AngularTests.slots
#print axioms XuGap.SelectedSector.AngularTests.uniform
end XuGap.SelectedSector
