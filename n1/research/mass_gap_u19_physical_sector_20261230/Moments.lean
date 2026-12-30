import PhysicalSector.Vector
import PhysicalSector.Concentration

/-! A bound in terms of two ordinary mixed Schwinger functions.
No probability law on finite-cutoff field values is used. -/

noncomputable section
open Filter MeasureTheory GoT LatticeGap
open scoped InnerProductSpace ComplexConjugate Topology
attribute [-instance] SchwartzKernel.instMeasurableSpacePts
namespace PhysicalSector

variable {k : ℕ} {tr : Trajectory} {R : Renormalization tr} {S : Schwinger}
    {v : Vacua} {σ : Label → Label}

theorem mixed (hs : LimitIs R S) (hv : IsLatticeLimit R v)
    (V : Fin k → Label) {f : Fin k → Test} (hf : TimeOrdered f) :
    Integrable (fun l => v.corr l V f) v.μ ∧
      (∫ l, v.corr l V f ∂v.μ) = S k V f := by
  obtain ⟨b, hb⟩ := hs
  obtain ⟨c, hc⟩ := hv.converges
  obtain ⟨b1, b2⟩ := hb k V f hf
  obtain ⟨c1, hi, c2⟩ := hc k V f hf
  refine ⟨hi, tendsto_nhds_unique c2 (b2.congr' ?_)⟩
  filter_upwards [b1, c1] with i u w using tendsto_nhds_unique u w

theorem sector_second (l : v.Λ) (ho : Operators (v.T l))
    (hc : ∀ k (V : Fin k → Label),
      Continues (v.T l) (fun j => v.read l (V j)) (v.W l k V))
    (hadj : ∀ V, (v.T l).star (v.read l V) = v.read l (σ V))
    (V : Fin k → Label) {f : Fin k → Test} (hf : Later f) :
    ‖v.corr l V f‖^2 ≤ (v.corr l (reflected σ V) (reflected adjoint f)).re := by
  have eq : (fun j => v.read l (reflected σ V j)) =
      reflected (v.T l).star (fun j => v.read l (V j)) := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
      simp only [reflected, Fin.append_left, Fin.append_right, hadj]
  have h := hc _ (reflected σ V)
  rw [eq] at h
  obtain ⟨w, hw, hw'⟩ := vector ho hf (hc _ V) h
  unfold Vacua.corr
  rw [hw, hw', Complex.ofReal_re]
  have b := norm_inner_le_norm (𝕜 := ℂ) ((v.T l).Ω : (v.T l).H) w
  rw [ho.fields.vacuum_norm, one_mul] at b
  exact pow_le_pow_left₀ (norm_nonneg _) b _

theorem second_moment (hs : LimitIs R S) (hv : IsLatticeLimit R v)
    (ho : ∀ᵐ l ∂v.μ, Operators (v.T l))
    (hadj : ∀ᵐ l ∂v.μ, ∀ V, (v.T l).star (v.read l V) = v.read l (σ V))
    (V : Fin k → Label) {f : Fin k → Test} (hf : Later f) (c : ℂ) :
    Integrable (fun l => ‖v.corr l V f - c‖^2) v.μ ∧
      (∫ l, ‖v.corr l V f - c‖^2 ∂v.μ) ≤
        (S (k+k) (reflected σ V) (reflected adjoint f)).re + ‖c‖^2 -
          2 * (S k V f * conj c).re := by
  haveI := v.prob
  obtain ⟨i, e⟩ := mixed hs hv V hf.1
  obtain ⟨j, u⟩ := mixed hs hv (reflected σ V) (reflected_ordered hf)
  rw [← e, ← u]
  apply variance i j _ c
  filter_upwards [ho, hv.continues, hadj] with l op con a using sector_second l op con a V hf

#print axioms PhysicalSector.mixed
#print axioms PhysicalSector.sector_second
#print axioms PhysicalSector.second_moment
end PhysicalSector
