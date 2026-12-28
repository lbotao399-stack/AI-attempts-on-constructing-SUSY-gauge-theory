import XuGap.ChargeTail

/-!
# From the quantitative inequalities on the physical tensor to Xu (1.3)

The angular and radial estimates enter only through BandEstimates.
All low charge tests, high spectral resolutions, and the cyclic
domain for the final Ward identity are supplied on the same sector.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)


variable (i : TripleIndex → ι)

def ContinuumSector.tensorFamily (p : TripleIndex) := originOp (X.fields.form (i p))

theorem ContinuumSector.energy_vanish
    (hi : ∀ p, X.fields.conjugate (i p) = i p) (hw : X.fields.stressInputs i)
    {d b : ℝ} (hd : 0 < d) (hdb : d < b) (hb : b ≤ 1)
    (hz : ∀ p, X.tensorFamily i p b = 0) : S.HP d = 0 :=
  X.ward_vanish hd (X.fields.stress_translation i hw)
    (fun _ hr => X.fields.charge_real i hi 0 hr) (X.charge_dies i hd hdb hb hz)

theorem ContinuumSector.gap_of_bands
    (hi : ∀ p, X.fields.conjugate (i p) = i p) (hw : X.fields.stressInputs i)
    {κ : Type*} [Fintype κ] [Nonempty κ] {grad : κ → ℝ → H →L[ℂ] H} {e₀ : ℝ}
    (h0 : e₀ ≤ 1) (h : BandEstimates S.cut (X.tensorFamily i) grad e₀) :
    ∃ d : ℝ, 0 < d ∧ S.HP d = 0 ∧
      LinearMap.range (S.cut d).toLinearMap =
        Submodule.span ℂ ({(X.fields.vacuum : H)} : Set H) ∧
      ∀ p ∈ jointSupport S.μ, p = 0 ∨ d^2 ≤ p.1^2 - ‖p.2‖^2 := by
  obtain ⟨e,he,he₀,hz⟩ := h.zero_compression
  have hd : 0 < e/4 := by positivity
  have hp := X.energy_vanish i hi hw hd (by linarith : e/4 < e/2) (by linarith) hz
  exact ⟨e/4,hd,hp,X.vacuum_range_mass hd hp⟩

#print axioms XuGap.ContinuumSector.energy_vanish
#print axioms XuGap.ContinuumSector.gap_of_bands

end XuGap
