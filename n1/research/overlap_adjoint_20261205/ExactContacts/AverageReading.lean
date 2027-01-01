import ExactContacts.SectorReading

/-!
# The integrated read on every nonzero finite law supported in the patch
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

theorem ae_integral_pos {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (q : μ ≠ 0) {f : Ω → ℝ} (a : Integrable f μ) (b : ∀ᵐ u ∂μ, 0 < f u) :
    0 < ∫ u, f u ∂μ := by
  rw [integral_pos_iff_support_of_nonneg_ae (b.mono fun _ t => t.le) a]
  have k : Function.support f =ᶠ[ae μ] Set.univ := by
    filter_upwards [b] with u h
    exact propext ⟨fun _ => Set.mem_univ u,fun _ => h.ne'⟩
  rw [measure_congr k]
  exact Measure.measure_univ_pos.mpr q

theorem average_error {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (q : μ ≠ 0) {w : Ω → ℝ} {v : Ω → ℂ} {z : ℂ} {ε : ℝ}
    (a : Integrable w μ) (c : Integrable v μ)
    (d : ∀ᵐ u ∂μ, 0 < w u ∧ ‖v u - (w u:ℂ)*z‖ < w u * ε) :
    0 < ∫ u, w u ∂μ ∧
    ‖(∫ u, v u ∂μ) / Complex.ofReal (∫ u, w u ∂μ) - z‖ < ε := by
  have p := ae_integral_pos q a (d.mono fun _ t => t.1)
  have i := c.sub' ((a.ofReal (𝕜:=ℂ)).mul_const z)
  have e := ae_integral_pos q ((a.mul_const ε).sub' i.norm)
    (d.mono fun _ t => sub_pos.mpr t.2)
  rw [integral_sub (a.mul_const ε) i.norm,integral_mul_const,sub_pos] at e
  have t := lt_of_le_of_lt (norm_integral_le_integral_norm _) e
  rw [integral_sub c ((a.ofReal (𝕜:=ℂ)).mul_const z),integral_mul_const,integral_ofReal] at t
  refine ⟨p,?_⟩
  rw [div_sub' (Complex.ofReal_ne_zero.mpr p.ne'),norm_div,Complex.norm_real,
    Real.norm_of_nonneg p.le,div_lt_iff₀ p,mul_comm ε]
  exact t

variable {h k : C(UnitBox,ℝ)} {ε ρ β : ℝ} {x y : CellSpace} (p : PatchChoice)
variable (b : Geometry) (t : Accurate p.s h k ε ρ b.n) (f : FixedLines p.s x y)
  (r : 0 < ρ) (a : 0 ≤ β)

include t f r a in
theorem average_reading {μ : Measure (Config b.n)} [IsFiniteMeasure μ] (q : μ ≠ 0)
    (l : ∀ᵐ U ∂μ, U ∈ patch (XuGap.MagneticGrid.reference p.s.ε b.n) (ρ/(b.n:ℝ))) :
    0 < ∫ U, sectorDensity β U ∂μ ∧
    ‖(∫ U, sampledPair h k β U ∂μ) / Complex.ofReal (∫ U, sectorDensity β U ∂μ) -
        continuumPair h k x y‖ < ε := by
  exact average_error q
    ((sector_continuous b β).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((sampled_continuous b h k β).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (l.mono fun _ u => ⟨sector_positive p b t r a u,weighted_error p b t f r a u⟩)

end ExactContacts.Marked
