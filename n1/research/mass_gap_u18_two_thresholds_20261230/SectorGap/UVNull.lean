import LatticeDag.FieldNodes

/-!
# One ultraviolet estimate suffices

Disintegration for the *same* selection, after zero vacuum energy, lets
one use the sector rank test also for the original label map. The kernel
of that map annihilates every sector field. The finite-dimensional rank
argument is LatticeDag.FieldNodes.rank_dim (#1862).
-/

noncomputable section
open scoped InnerProductSpace
open MeasureTheory GoT LatticeGap LatticeDag.FieldNodes

namespace SectorGap.UV

/-- No additional Euclidean two-point limit is required for this node.
The vacuum sector used for this dimension comparison may be discarded. -/
theorem null_of_sectors {P : Programme} (d : Disintegration)
    (fo : P.FieldOperators) (energy : P.VacuumEnergyZero) (lo : P.GradedLocality)
    (lr : P.LorentzRestored) (su : P.Supercharges) (st : P.StressTranslates)
    (test : SectorFreeLimit P) : P.NullFields := by
  intro s n
  have en := energy s
  obtain ⟨D,hD⟩ := d (P.limit s).T (fo s).1 (lr s en).1 (su s en).1
    ⟨(fo s).2, lo s en, (lr s en).2, (su s en).2, st s en⟩
  letI := D.prob
  obtain ⟨a, ha⟩ := (test s en D hD).exists
  obtain ⟨r, T, m, g, h, Γ, -, -, -, -, -, t, ker⟩ := ha n
  refine rank_dim (J := Label.dim n) _ _ T (fun q W => ∑ b,
    (innerₛₗ ℂ ((D.F a).field ((P.limit s).read (T q W)) (h q b) (D.F a).Ω : (D.F a).H)) ∘ₗ
      (D.F a).U.smooth.subtype ∘ₗ LinearMap.applyₗ (D.F a).Ω ∘ₗ LinearMap.applyₗ (h q b) ∘ₗ
      (D.F a).field ∘ₗ (P.limit s).read ∘ₗ (Label.dim n).subtype ∘ₗ T q)
      Γ ?_ (fun W V => ?_) fun V hV => ker V (hV V)
  · intro q W V hV
    rw [LinearMap.mem_ker] at hV
    rw [LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun b _ => by simp [hV]
  · simp only [LinearMap.sum_apply]
    exact t V W

end SectorGap.UV
#print axioms SectorGap.UV.null_of_sectors
