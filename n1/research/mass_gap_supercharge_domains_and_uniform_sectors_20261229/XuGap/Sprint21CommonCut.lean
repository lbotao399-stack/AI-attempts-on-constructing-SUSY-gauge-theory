import XuGap.Sprint21WardRate
import XuGap.FixedTransfer

/-!
# A common closed cut from a single small hook reading

All three spectral objects come from the same JointSpectrum. Each fiber
can have its own Hilbert space, word algebra and final strong exhaustion.
The starting energy and the constants for the shrinking argument are common.
-/

noncomputable section
namespace XuGap.Sprint21
open MeasureTheory Filter Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A statement about the actual closed spectral cuts, including atoms. -/
theorem equal_cuts (J : JointSpectrum H) {d : ℝ} (hd : 0 < d)
    (h : ∀ v, J.μ v {p | 0 < p.1 ∧ p.1 ≤ d} = 0) : J.cut d = J.cut 0 := by
  let f := fun p => energySymbol d p - energySymbol 0 p
  have hf : BoundedSymbol f := by
    refine ⟨(energySymbol_bounded d).1.sub (energySymbol_bounded 0).1, 2, fun p => ?_⟩
    exact (norm_sub_le _ _).trans
      ((add_le_add (energySymbol_unit d p) (energySymbol_unit 0 p)).trans (by norm_num))
  apply sub_eq_zero.mp
  unfold JointSpectrum.cut
  rw [← J.sub (energySymbol_bounded d) (energySymbol_bounded 0)]
  change J.read f = 0
  apply ContinuousLinearMap.ext
  intro v
  have heq : ∀ᵐ p ∂J.μ v, ‖f p‖^2 = (0:ℝ) := by
    have hout : ∀ᵐ p ∂J.μ v, ¬(0 < p.1 ∧ p.1 ≤ d) := by
      simpa only [ae_iff, not_not] using h v
    filter_upwards [hout] with p hp
    by_cases hz : p.1 ≤ 0
    · simp [f,energySymbol,hz,hz.trans hd.le]
    · have ht : ¬ p.1 ≤ d := fun ht => hp ⟨lt_of_not_ge hz,ht⟩
      simp [f,energySymbol,hz,ht]
  have hz := (J.square hf v).trans (integral_congr_ae heq)
  rw [integral_zero] at hz
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)

/-- A register of bounded top-band readings. A physical realization must
identify these with the hook and its first derivatives on that band. -/
structure Fiber (ι κ : Type) where
  H : Type
  [normed : NormedAddCommGroup H]
  [inner : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  J : JointSpectrum H
  hook : ι → H →L[ℂ] H
  derivative : κ → H →L[ℂ] H
  Ω : H
  α : Type
  word : α → H
  translate : (Fin 4 → ℝ) → H →L[ℂ] H

attribute [instance] Fiber.normed Fiber.inner Fiber.complete

variable {ι κ : Type} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]

def Fiber.D (f : Fiber ι κ) := block f.J f.hook
def Fiber.G (f : Fiber ι κ) := block f.J f.derivative

/-- Local Ward and transfer data on just the cuts used. The range at
zero is a vacuum hypothesis. No positive-energy cut is identified here. -/
structure Inputs (f : Fiber ι κ) (e : ℝ) (c : Costs) : Prop where
  split : Split (magnitude f.D) (magnitude f.G) e c.S
  tests : Tests f.D f.G e c.C c.m c.K
  cyclic : Dense (↑(Submodule.span ℂ (range f.word)) : Set f.H)
  ward : Nonempty (ResolvedWard volume f.translate f.Ω f.word
    (f.J.cut (e/4)) (f.J.cut (e/2)) (f.J.HP (e/4)) (fun i => f.D i (e/2)))
  normalized : ‖f.Ω‖ = 1
  vacuum : LinearMap.range (f.J.cut 0).toLinearMap = Submodule.span ℂ ({f.Ω} : Set f.H)
  boost : ∀ p ∈ jointSupport f.J.μ, ∀ u : ℝ, 0 < u → ∃ q ∈ jointSupport f.J.μ,
      q.1 = (u * (p.1 - ‖p.2‖) + (p.1 + ‖p.2‖)/u)/2

def Gap (f : Fiber ι κ) (d : ℝ) : Prop :=
  f.J.HP d = 0 ∧ f.J.cut d = f.J.cut 0 ∧
  ‖f.Ω‖ = 1 ∧ LinearMap.range (f.J.cut d).toLinearMap = Submodule.span ℂ ({f.Ω} : Set f.H) ∧
  ∀ p ∈ jointSupport f.J.μ, p = 0 ∨ d^2 ≤ p.1^2 - ‖p.2‖^2

theorem one_test {f : Fiber ι κ} {e : ℝ} {c : Costs} {a N k : ℕ}
    (he : 0 < e) (ha : 2 ≤ a) (hN : 25 ≤ N) (hm : 2*c.m < N)
    (hr : 24*a ≤ (a-1)*N) (large : c.Large a N k)
    (data : Inputs f e c) (start : Initial f.D e k) : Gap f (e/4) := by
  have hz := (hook_rate f.J f.hook f.G he ha hN hm hr large data.split data.tests start).2
  obtain ⟨w⟩ := data.ward
  have hp := w.toWardBand.zero_energy data.cyclic hz
  have hd : 0 < e/4 := by positivity
  have hcut := equal_cuts f.J hd (measure_empty _ _ (f.J.spectral _) hp)
  exact ⟨hp, hcut, data.normalized, by rw [hcut]; exact data.vacuum,
    sector_invariant_mass f.J.μ f.J.HP (fun d _ => f.J.spectral d)
      f.J.support_future data.boost hd hp⟩

variable {Λ : Type*} [MeasurableSpace Λ]

/-- The input identities and the norm estimate may initially hold off
different null sets for each fixed e. Only the chosen e is used. -/
theorem common_cut (μ : Measure Λ) (F : Λ → Fiber ι κ) (c : Costs)
    {a N : ℕ} (ha : 2 ≤ a) (hN : 25 ≤ N) (hm : 2*c.m < N)
    (hr : 24*a ≤ (a-1)*N) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, 0 < e →
      (∀ᵐ t ∂μ, Inputs (F t) e c) →
      (∀ᵐ t ∂μ, magnitude (F t).D e ≤ δ * e^5) →
      ∀ᵐ t ∂μ, Gap (F t) (e/4) := by
  obtain ⟨k,large⟩ := c.choose_base a N
  refine ⟨1 / (((2:ℝ)^k)^5 * ((2:ℝ)^(base k))^12), by positivity, ?_⟩
  intro e he data start
  filter_upwards [data,start] with t ht hs
  refine one_test he ha hN hm hr large ht ?_
  unfold Initial
  simpa only [div_eq_mul_inv, one_mul, mul_comm] using hs

/-- A sequence of common small readings suffices. Choose one energy after
the order and the smallness constant, never separately on each fiber. -/
theorem common_positive (μ : Measure Λ) (F : Λ → Fiber ι κ) (c : Costs)
    {N : ℕ} (hN : 25 ≤ N) (hm : 2*c.m < N)
    (small : ∀ δ : ℝ, 0 < δ → ∃ e : ℝ, 0 < e ∧
      (∀ᵐ t ∂μ, Inputs (F t) e c) ∧ (∀ᵐ t ∂μ, magnitude (F t).D e ≤ δ * e^5)) :
    ∃ d : ℝ, 0 < d ∧ ∀ᵐ t ∂μ, Gap (F t) d := by
  obtain ⟨δ,hδ,h⟩ := common_cut μ F c (a := 25) (by norm_num) hN hm
    (by norm_num; omega)
  obtain ⟨e,he,data,start⟩ := small δ hδ
  exact ⟨e/4, by positivity, h e he data start⟩

end XuGap.Sprint21

#print axioms XuGap.Sprint21.equal_cuts
#print axioms XuGap.Sprint21.one_test
#print axioms XuGap.Sprint21.common_cut
#print axioms XuGap.Sprint21.common_positive
