import ExactContacts.APTransfer
import LinkVolume.GaugeBounds

/-!
# Uniform pricing at the gauge fluctuation scale
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm ComplexOrder
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GaugeMass
open XuGap.ActualU2FlatKinetic XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1AdjointAlgebraU01
variable {n : ℕ} [NeZero n]
open MeasureTheory XuGap.OriginalMeasure XuGap.ActualU1SourceWellDefinedU01
open XuGap.ActualU1AdmittedPolarityU01 XuGap.MagneticGrid
open Marked
variable {β r : ℝ} {U V : Config n}
variable {R ρ c ε : ℝ}

omit [NeZero n] in
theorem transported_near (p : Usable r) (a : U ∈ patch 1 r) {t : ℝ}
    (i : t ∈ Icc (1/4:ℝ) 1) : LinkVolume.near (transport (identityConfig n) t U) (3*r) := by
  intro l
  rw [transport,identityConfig,mul_one]
  have b := (patch_unit a l).le
  exact (move_distance i (b.trans p.2.1)).trans (by linarith)

theorem radius_cost (w : 1 ≤ R) (q : ρ ≤ 1/12) (l : 0 < ρ) (z : β ≤ R^2) :
    8*β*(3*(ρ/R))^2 ≤ 1 := by
  have h := zero_lt_one.trans_le w
  calc
    _ ≤ 8*R^2*(3*(ρ/R))^2 := by gcongr
    _ = 72*ρ^2 := by field_simp; ring
    _ ≤ 1 := by nlinarith

theorem radius_le (w : 1 ≤ R) (l : 0 < ρ) : ρ/R ≤ ρ :=
  div_le_self l.le w

theorem gauge_price (p : 0 < c) (a : ∀ P : Mat2, ‖1-P‖ ≤ ε → c ≤ collar P)
    (l : 0 < ρ) (m : ρ ≤ 1/12) (v : 12*ρ ≤ ε) (w : 1 ≤ R) (d : 0 ≤ β)
    (z : β ≤ R^2) (q : Usable (ρ/R)) {t : ℝ} (i : t ∈ Icc (1/4:ℝ) 1)
    (h : U ∈ patch 1 (ρ/R)) :
    (Real.exp β * (Real.exp (-1)*c))^(6*n^4) ≤
      gaugeDensity β (transport (identityConfig n) t U) :=
  LinkVolume.gauge_lower p.le a d (by linarith only [radius_le w l,v])
    (transported_near q h i) (radius_cost w m l z)

theorem ap_floor :
    ∃ d : ℝ, 0 < d ∧ ∀ (g : Geometry) (β R : ℝ), 0 ≤ β → 1 ≤ R → β ≤ R^2 →
    Real.exp β^(6*g.n^4) * d^(g.n^4) * R⁻¹^(9*g.n^4+3) ≤
      ‖denominator (n:=g.n) β 0‖ := by
  obtain ⟨k,y,h⟩ := ap_transfer
  obtain ⟨c,ε,p,a,u⟩ := LinkVolume.collar_core
  obtain ⟨s,b,t⟩ := usable_radius
  let ρ := min s (min (1/12) (ε/12))
  have l : 0 < ρ := by unfold ρ; positivity
  obtain ⟨l₀,l₁,l₂⟩ : ρ ≤ s ∧ ρ ≤ 1/12 ∧ 12*ρ ≤ ε := by
    obtain ⟨i,j⟩ := le_min_iff.mp (le_refl ρ)
    obtain ⟨k,g⟩ := le_min_iff.mp j
    exact ⟨i,k,by linarith⟩
  refine ⟨(Real.exp (-1)*c)^6*k*ρ^12,by positivity,fun g β R e w z => ?_⟩
  have f := zero_lt_one.trans_le w
  have q := t (ρ/R) (by positivity) ((radius_le w l).trans l₀)
  have d := h g β (ρ/R) ((Real.exp β * (Real.exp (-1)*c))^(6*g.n^4)) q (by positivity)
    (fun _ i _ j => gauge_price p u l l₁ l₂ w e z q i j)
  refine le_trans ?_ d
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (tree_scale (pow_pos (NeZero.pos g.n) 4) l (l₁.trans (by norm_num)) f) (by positivity))
  simp only [mul_pow,←pow_mul]
  exact le_of_eq (by ring)

end ExactContacts.Radial
