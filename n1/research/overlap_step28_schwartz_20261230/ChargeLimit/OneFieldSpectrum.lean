import ChargeLimit.OneFieldEnergy
import ChargeLimit.OneFieldPrior

/-! From local two-point derivative tests to spectral support on single fields. The converse below uses only the spectral input on the original theory. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.OneField
open Physical GNS Spectrum Ordered
variable {T : QuantumTheory} {W : SectorBase T} {m : Word → ℂ}
variable {B : TestFamily} {z y w : ℂ}

open Spectral

theorem Inequalities.on_space (W : SectorBase T)
    (h : Inequalities B (vacuumNumber (kinBase W))) (d : Paper.Field) :
    NonnegativeOn (translationCore W) (sectorSpace W d) := by
  intro s u hu
  obtain ⟨f,hf⟩ := hu
  change state W d f = (u:T.H) at hf
  change 0 ≤ (∑ μ, spin s μ * ⟪(u:T.H),T.momentum μ (u:T.H)⟫_ℂ).re
  rw [← hf]
  simp only [momentum_pair W]
  exact h.all W d f s

theorem Inequalities.single (W : SectorBase T)
    (h : Inequalities B (vacuumNumber (kinBase W))) : Single W := by
  intro d f _ g hg
  exact (h.on_space W d).support (stable W d) (included W d) g hg
    ((sectorSpace W d).le_topologicalClosure ⟨f,rfl⟩)

theorem Inequalities.samples (hl : LocalMoments m) (h : Inequalities B m) :
    Samples B m := by
  obtain ⟨T,W,_,he⟩ := hl.cyclic
  rw [← he] at h ⊢
  intro g hg d f hf
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hf
  exact (zeroTest_iff W g [(d,f)]).mpr
    (h.single W d f (Physical.supported.compact (B.inside n hn)) g (valid B hg))

theorem energy_of_spectrum (B : TestFamily) (W : SectorBase T) (h : SpectrumCondition T) :
    Inequalities B (vacuumNumber (kinBase W)) := by
  intro d f _ s
  have hh := (Realization.spectrum_iff W).mp h s
    (T.field d f (vacuum (kinBase W)))
  rw [Spectral.Rep.Core.combine_apply,inner_sum] at hh
  simp only [inner_smul_right] at hh
  unfold amount vector
  simp only [← momentum_pair W]
  exact hh

end ChargeLimit.OneField
