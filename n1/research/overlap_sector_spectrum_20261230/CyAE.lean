import CyClaim

/-!
# Multiplication identities are closed under simultaneous L² limits
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
namespace CyclicSpectrum
variable {T : Theory}

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

theorem multiply_limit {f h : ℕ → Lp ℂ 2 μ} {y z : Lp ℂ 2 μ}
    (a : Tendsto f atTop (𝓝 y)) (b : Tendsto h atTop (𝓝 z))
    (m : X → ℂ) (e : ∀ n, h n =ᵐ[μ] (fun x => m x * f n x)) :
    z =ᵐ[μ] (fun x => m x * y x) := by
  obtain ⟨p,i,u⟩ := (tendstoInMeasure_of_tendsto_Lp a).exists_seq_tendsto_ae
  obtain ⟨q,j,v⟩ := (tendstoInMeasure_of_tendsto_Lp (b.comp i.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [u,v,ae_all_iff.mpr e] with x hx hy hz
  apply tendsto_nhds_unique hy
  exact (((hx.comp j.tendsto_atTop).const_mul (m x))).congr'
    (Eventually.of_forall fun n => (hz (p (q n))).symm)

#print axioms CyclicSpectrum.multiply_limit
end CyclicSpectrum
