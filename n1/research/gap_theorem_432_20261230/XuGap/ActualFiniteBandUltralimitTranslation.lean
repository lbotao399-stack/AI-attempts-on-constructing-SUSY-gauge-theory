import XuGap.ActualFiniteBandUltralimitMaps
import XuGap.TranslationWaves

/- Actual rescaled translations on the finite-band ultralimit Hilbert.
Pinned concatenated Lean4.19 trust-zero EXIT0, no warnings,
16 printed theorems only standard allowed logic axioms. -/

noncomputable section

open Filter Topology Set Metric

open scoped InnerProductSpace ComplexConjugate

namespace XuGap

namespace ActualUltraPreHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)

theorem hilbert_ext_embed {F G : Hilbert U S e he →L[ℂ] Hilbert U S e he}
    (h : ∀ u, F (embed U S e he u) = G (embed U S e he u)) : F = G := by
  apply ContinuousLinearMap.ext
  intro x
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq F.continuous G.continuous
  | ih u => exact h u

def scaledTranslation (x : FourMomentum) : Hilbert U S e he →L[ℂ] Hilbert U S e he :=
  mapHilbert U S e he (fun n => S.U ((e n)⁻¹ • x)) 1
    (fun n => by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro v
      rw [one_mul,S.unitary])
    (fun L hL => ⟨L,hL,fun n v hv => by
      have hh := DFunLike.congr_fun (S.U_cut ((e n)⁻¹ • x) (e n * L)).eq v
      change S.U ((e n)⁻¹ • x) (S.cut (e n * L) v) =
        S.cut (e n * L) (S.U ((e n)⁻¹ • x) v) at hh
      rw [hv] at hh
      exact hh.symm⟩)

theorem scaledTranslation_zero :
    scaledTranslation U S e he 0 = 1 := by
  apply hilbert_ext_embed
  intro u
  unfold scaledTranslation
  rw [mapHilbert_embed]
  change embed U S e he _ = embed U S e he u
  congr 1
  apply (equiv U S e he).injective
  apply Subtype.ext
  funext n
  change S.U ((e n)⁻¹ • (0:FourMomentum)) (u.seq.val n) = u.seq.val n
  simp [S.U_zero]

end ActualUltraPreHilbert

end XuGap
