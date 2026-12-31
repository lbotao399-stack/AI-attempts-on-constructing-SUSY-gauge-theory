import TwistedVacuum.Target

/-! Independent bare inverse coupling for the actual fitted comparison
trajectory of Gram trajectory (1)-(5) and Vacuum Lemma 2.
Keep the frozen original Schedule and Inputs unchanged. The geometry,
physical ZA/ZP and physical scalar S.w still come from fam.tr.
This source is a parallel consumer, not a supplier of actual fit arrays. -/
noncomputable section
namespace TwistedVacuum
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap LatticeDag.Energy

structure AuxSchedule where
  β : ℕ → ℝ
  u : ℕ → ℝ
  m : ℕ → ℝ
  β_nonneg : ∀ N, 0 ≤ β N
  u_nonneg : ∀ N, 0 ≤ u N

def AuxSchedule.A (p : AuxSchedule) (tr : Trajectory) (i N : ℕ) : ℝ :=
  heatA (tr.size i N) (p.β N) (p.u N) (p.m N)

def AuxSchedule.P (p : AuxSchedule) (tr : Trajectory) (i N : ℕ) : ℝ :=
  heatP (tr.size i N) (p.β N) (p.u N) (p.m N)

theorem aux_scheduled_bound (p : AuxSchedule) (tr : Trajectory) (i : ℕ) :
    ∀ᶠ N in atTop, |p.P tr i N| ≤ p.A tr i N := by
  filter_upwards [boxes tr i] with N hn
  exact thermal_bound hn (p.β_nonneg N) (p.u_nonneg N) (p.m N)

variable {fam : CouplingFamily}

structure AuxInputs {X : ℕ → ℕ → Type} [∀ s N, PseudoMetricSpace (X s N)]
    (q : Scale) (S : Disk fam) (i : ℕ) (δ : ℝ) where
  originalA : Arrays X
  auxiliaryA : Arrays X
  originalP : Arrays X
  auxiliaryP : Arrays X
  extract : Extraction q X
  path : AuxSchedule
  scalar : ℕ → ℝ
  comparison : Close originalA auxiliaryA
  seam : SeamBound q originalA originalP
  other_seam : SeamBound q auxiliaryA auxiliaryP
  same_step : CommonStep q originalP auxiliaryP
  terminalA : Stable originalA auxiliaryA (normalized (S.w δ i) (ZA fam δ i))
    (normalized scalar (path.A (fam.tr δ) i))
  terminalP : Stable originalP auxiliaryP
    (withShift (S.w δ i) (extract.sum originalA originalP) (ZP fam δ i))
    (withShift scalar (extract.sum auxiliaryA auxiliaryP) (path.P (fam.tr δ) i))
  sizeP : ∃ T, ∀ᶠ N in atTop,
    |withShift scalar (extract.sum auxiliaryA auxiliaryP) (path.P (fam.tr δ) i) N| ≤ T

variable {X : ℕ → ℕ → Type} [∀ s N, PseudoMetricSpace (X s N)]
variable {q : Scale} {S : Disk fam} {δ : ℝ} {i : ℕ}

theorem AuxInputs.remove_P (d : AuxInputs (X := X) q S i δ) :
    Tendsto (fun N => Real.exp (-S.w δ i N) * ZP fam δ i N -
      Real.exp (-d.scalar N) * d.path.P (fam.tr δ) i N) atTop (𝓝 0) :=
  remove_shift d.extract d.comparison d.seam d.other_seam d.same_step d.terminalP d.sizeP

theorem AuxInputs.compare (d : AuxInputs (X := X) q S i δ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N in atTop, |Real.exp (-S.w δ i N) * ZP fam δ i N| ≤
      Real.exp (-S.w δ i N) * ZA fam δ i N + ε :=
  transfer (aux_scheduled_bound d.path (fam.tr δ) i) (d.terminalA.limit d.comparison)
    (remove_shift d.extract d.comparison d.seam d.other_seam d.same_step d.terminalP d.sizeP)
    ε he

def AuxLocalBounds (S : Disk fam) : Prop :=
  ∀ i, ∀ δ ∈ fam.I, ∃ (q : Scale) (X : ℕ → ℕ → Type)
    (d : ∀ s N, PseudoMetricSpace (X s N)), Nonempty (@AuxInputs fam X d q S i δ)

theorem aux_twist_bound (S : Disk fam) (h : AuxLocalBounds S) :
    LatticeDag.Energy.TwistBound S := by
  intro i δ hd ε he
  obtain ⟨q,X,d,⟨w⟩⟩ := h i δ hd
  letI : ∀ s N, PseudoMetricSpace (X s N) := d
  filter_upwards [w.compare ε he] with N hN
  exact (le_abs_self _).trans hN

#print axioms TwistedVacuum.aux_scheduled_bound
#print axioms TwistedVacuum.AuxInputs.remove_P
#print axioms TwistedVacuum.AuxInputs.compare
#print axioms TwistedVacuum.aux_twist_bound

end TwistedVacuum
end
