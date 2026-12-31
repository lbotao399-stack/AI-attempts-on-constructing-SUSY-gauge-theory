import ChargeLimit.BlockSum
import ChargeLimit.RankDimension

/-! Finite vacuum rank produces an ergodic decomposition. All hypotheses
are scalar conditions on the aggregate. In particular there is no list of
candidate sectors, cluster limit or analytic continuation in the input. -/
noncomputable section
open Paper
namespace ChargeLimit.GNS
open Physical Ordered Vacua

structure Split (m : Word → ℂ) (k : ℕ) where
  n : ℕ
  bound : n ≤ k
  p : Fin n → ℝ
  M : Fin n → Word → ℂ
  pos : ∀ i, 0 < p i
  total : ∑ i, p i = 1
  axioms : ∀ i, MomentAxioms (M i)
  distinct : Function.Injective M
  mean : ∀ w, m w = ∑ i, (p i:ℂ) * M i w

theorem sector_split {T : QuantumTheory} (W : SectorBase T) (hu : ‖T.vacuum‖ = 1)
    (ha : Vacua.Antisymmetric T) (hs : SpectrumCondition T) {k : ℕ}
    (hr : RankAtMost (vacuumNumber (kinBase W)) k) :
    Nonempty (Split (vacuumNumber (kinBase W)) k) := by
  obtain ⟨h,hk⟩ := dimension W hr
  letI := h
  obtain ⟨F⟩ := frame W
  exact ⟨⟨_,hk,F.weight,F.number,F.pos,by rw [F.sum_weights,hu,one_pow],
    fun i => F.axioms i ha hs,F.distinct,F.mixture⟩⟩

theorem SpectralMoments.split {m : Word → ℂ} (h : SpectralMoments m) {k : ℕ}
    (hr : RankAtMost m k) : Nonempty (Split m k) := by
  let Z : Data := ⟨fun _ _ => 0⟩
  let R := hilbert h.fields.positive
  let W := R.prior h.invariant Z h.fields
  have he : vacuumNumber (kinBase W) = m := funext fun w => R.moment h.invariant Z _ w
  have hs := Realization.spectrum W (R.canonical h.invariant Z h.fields) (he.symm ▸ h.energy)
  have hu : ‖(R.theory h.invariant Z).vacuum‖ = 1 := R.vacuum_unit h.fields.unit
  have ha : Vacua.Antisymmetric (R.theory h.invariant Z) :=
    fun ρ σ α f u => DFunLike.congr_fun (R.antisymmetric h.fields ρ σ α f) u
  rw [← he] at hr ⊢
  exact sector_split W hu ha hs hr

end ChargeLimit.GNS
