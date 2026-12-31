import TexClaim
import ThtEnd
import HspCenter

/-!
# Norm preservation and continuity estimates for the fixed part
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace HeatLimit

open SectorMoments
variable {T : Theory} {D : Decomposition T}
variable {v : T.H} {w : ∀ x, (D.F x).H}

theorem proj_limit {f : ℕ → T.H} (h : Tendsto f atTop (𝓝 v)) :
    Tendsto (fun n => (proj T (f n) : T.H)) atTop (𝓝 (proj T v : T.H)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp h ε hε] with n hn
  have a : Fixed T ((proj T (f n) : T.H) - (proj T v : T.H)) := by
    intro x; rw [map_sub,fixed_proj _ x,fixed_proj _ x]
  have e : (proj T (f n) : T.H) - (proj T v : T.H) = (proj T (f n - v) : T.H) := by
    apply MixedVacuum.fixed_eq a (fixed_proj _)
    intro u hu
    rw [inner_sub_right,test_proj hu,test_proj hu,test_proj hu,inner_sub_right]
  rw [dist_eq_norm,e]
  exact (proj_norm _).trans_lt (by rwa [← dist_eq_norm])

theorem amplitude_le (d : Decomposes D) (u : ∀ x, (D.F x).H) :
    (fun x => ‖amplitude D u x‖ ^ 2) ≤ᵐ[D.μ] fun x => ‖u x‖ ^ 2 := by
  filter_upwards [good_fields d] with x hx
  have h : ‖amplitude D u x‖ ≤ ‖((D.F x).Ω : (D.F x).H)‖ * ‖u x‖ :=
    norm_inner_le_norm _ _
  rw [hx.vacuum_norm,one_mul] at h
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

theorem full_sq (h : Fields T) (d : Decomposes D) (u : Approx D v w) :
    Integrable (fun x => ‖w x‖ ^ 2) D.μ ∧ (∫ x, ‖w x‖ ^ 2 ∂D.μ) = ‖v‖ ^ 2 := by
  obtain ⟨i,e⟩ := pair_limit h d.average (good_fields d) u u
  simp only [inner_self_eq_norm_sq_to_K,Complex.coe_algebraMap,← Complex.ofReal_pow] at i e
  rw [integral_complex_ofReal] at e
  exact ⟨by simpa only [RCLike.re_to_complex,Complex.ofReal_re] using i.re,Complex.ofReal_injective e⟩

#print axioms HeatLimit.proj_limit
#print axioms HeatLimit.amplitude_le
#print axioms HeatLimit.full_sq
end HeatLimit
