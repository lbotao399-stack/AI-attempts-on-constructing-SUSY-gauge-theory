import SelectedSector.AllSlots

/-! Necessary and sufficient scalar cancellation estimates for
one common coefficient curve. No boundedness or limiting value of
that curve enters either direction. -/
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

def Fits (p : Separated I V) (L : SiteData I V) (W : TensorWindow B₀ q)
    (out : Fin k → V) (M : Submodule ℂ (NativeCanonicalCoordinates d q k)) (z : ℝ → M) : Prop :=
  ∀ i x y, ∃ b δ : ℝ, 0 ≤ b ∧ 0 < δ ∧ ∀ᶠ t in atTop, ∀ ω : UnitSphere₃,
    ‖observed L W t (i,ω,x,y) - response p out M (i,ω,x,y) (z t)‖ ≤
      b * Real.exp (-δ*t)

theorem Fits.path {z : ℝ → M} (h : Fits p L W out M z) (i x y) (γ : ℝ → UnitSphere₃) :
    PowerError (fun t => observed L W t (i,γ t,x,y) -
      response p out M (i,γ t,x,y) (z t)) := by
  obtain ⟨b,δ,hb,hδ,u⟩ := h i x y
  exact ⟨b,δ,hb,hδ,u.mono fun t ht => ht (γ t)⟩

theorem Fits.tests {z : ℝ → M} (h : Fits p L W out M z) :
    AngularTests p L W out M := by
  intro i x y m s c e γ
  let u := fun j t => c j (γ t) * (observed L W t (s j) - response p out M (s j) (z t))
  have g : ∀ j, PowerError (u j) := by
    intro j
    apply (h.path (s j).1 (s j).2.2.1 (s j).2.2.2 (fun _ => (s j).2.1)).control
      (norm_nonneg (c j))
    intro t
    unfold u
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((c j).norm_coe_le_norm (γ t)) (norm_nonneg _)
  apply ((h.path i (slotUnit x) (slotUnit y) γ).sub (PowerError.finset Finset.univ g)).congr
  filter_upwards with t
  simp only [e,u,mul_sub,Finset.sum_sub_distrib]
  ring

theorem AngularTests.fits (h : AngularTests p L W out M)
    (a : Interpolation (response p out M)) :
    Fits p L W out M (sampled a L W) := by
  intro i x y
  obtain ⟨b,δ,hb,hδ,u⟩ := h.uniform a i x y
  refine ⟨b,δ,hb,hδ,?_⟩
  filter_upwards [u] with t ht ω
  have k := ht ω
  rw [coefficients_read] at k
  exact k

theorem angular_iff : AngularTests p L W out M ↔
    ∃ z : ℝ → M, Continuous z ∧ Fits p L W out M z := by
  constructor
  · intro h
    obtain ⟨a⟩ := interpolation_exists (response p out M)
    exact ⟨sampled a L W,sampled_continuous a L W,h.fits a⟩
  · rintro ⟨z,_,hz⟩
    exact hz.tests

#print axioms XuGap.SelectedSector.Fits
#print axioms XuGap.SelectedSector.Fits.path
#print axioms XuGap.SelectedSector.Fits.tests
#print axioms XuGap.SelectedSector.AngularTests.fits
#print axioms XuGap.SelectedSector.angular_iff
end XuGap.SelectedSector
