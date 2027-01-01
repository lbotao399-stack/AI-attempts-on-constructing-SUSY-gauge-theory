import TargetStressTransfer.Common

/-! The single-field heat estimate follows from the two original infrared estimates and the literal local action on real-time smears. No intermediate-state or transfer-decay hypothesis remains. -/

namespace TargetStressTransfer
open Filter Topology
noncomputable section
open GoT GoT.PoincareRep GoT.Band TargetStressDecay
open scoped InnerProductSpace FourierTransform
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H)
local notation "Op" => H →L[ℂ] H
open MeasureTheory
open scoped SchwartzMap LineDeriv ComplexConjugate ContDiff
variable {κ : ℝ → GoT.Test}
local notation "Field" => Module.End ℂ U.smooth
variable {ι : Type*} [Fintype ι]
variable [Nonempty ι]

theorem decay (sp : U.SpectrumIn forwardCone) (heat : Recon.IsHeat κ)
    {φ : ι → GoT.Test → Field} {F : ι → ℝ → Op}
    (a : ∀ i, Recon.Bounded U (φ i)) (b : ∀ i, Recon.Gives U κ (F i) (φ i))
    (c : ∀ i, Recon.PointForm U κ (F i))
    {f : Fin 4 → ι → GoT.Test} {g : GoT.Test} (gm : mass g = 1) (gc : cost g = 1)
    (eq : Acts U φ f g)
    {h : GoT.Test} (m : mass h = 1) {A e : ℝ} (ha : 0 ≤ A) (he : 0 < e)
    (lo : LowReading U (fun i => slice U (F i)) h A e)
    (soft : Tendsto (scaled (spectral U F) 5) (𝓝[>] 0) (𝓝 0)) :
    ∀ M, Short (spectral U F) (5+M) ∧ Long (height F) (5+M) := by
  obtain ⟨N,_,t⟩ := original (η := ι × Fin 4) U sp heat c
  obtain ⟨d,p,q,l⟩ := simultaneous U sp heat a b c gm gc eq he
  have k : LowReading U (fun i => slice U (F i)) h A d :=
    fun E u v => lo E u (v.trans q)
  exact t _ A (4*moment h) (budget f 0) (2^(N+1)*budget f (N+1)) d (N+1) p ha
    (mul_nonneg (by norm_num) (moment_nonneg _)) (budget_nonneg _ _)
    (mul_nonneg (by positivity) (budget_nonneg _ _)) (Nat.lt_succ_self _) soft
    (resolve U sp (fun i => coherent U sp heat (c i)) m k) (l (N+1))

theorem finite (sp : U.SpectrumIn forwardCone) (heat : Recon.IsHeat κ)
    {φ : ι → GoT.Test → Field} {F : ι → ℝ → Op}
    (a : ∀ i, Recon.Bounded U (φ i)) (b : ∀ i, Recon.Gives U κ (F i) (φ i))
    (c : ∀ i, Recon.PointForm U κ (F i))
    {f : Fin 4 → ι → GoT.Test} {g : GoT.Test} (gm : mass g = 1) (gc : cost g = 1)
    (eq : Acts U φ f g)
    {h : GoT.Test} (m : mass h = 1) {A e : ℝ} (ha : 0 ≤ A) (he : 0 < e)
    (lo : LowReading U (fun i => slice U (F i)) h A e)
    {k N : ℕ} {W : ℝ} (w : 0 ≤ W) (growth : ∀ x, 0 < x → spectral U F x ≤ W * (1+x)^(5+k))
    (ord : 24 < N) (summ : 2*(5+k) < N) :
    ∃ d : ℝ, 0 < d ∧ d ≤ e ∧
      (Calibrated (height F) (max A (2*(4*moment h))) (budget f 0)
        (2^N*budget f N) d W (5+k) ↔
      ∀ M, Short (spectral U F) (5+M) ∧ Long (height F) (5+M)) := by
  obtain ⟨d,p,q,l⟩ := simultaneous U sp heat a b c gm gc eq he
  have z : LowReading U (fun i => slice U (F i)) h A d :=
    fun E u v => lo E u (v.trans q)
  exact ⟨d,p,q, all_orders U sp heat c p ha
    (mul_nonneg (by norm_num) (moment_nonneg _)) (budget_nonneg _ _)
    (mul_nonneg (by positivity) (budget_nonneg _ _)) w growth ord summ
    (resolve U sp (fun i => coherent U sp heat (c i)) m z) (l N)⟩

end
end TargetStressTransfer

#print axioms TargetStressTransfer.decay
#print axioms TargetStressTransfer.finite
