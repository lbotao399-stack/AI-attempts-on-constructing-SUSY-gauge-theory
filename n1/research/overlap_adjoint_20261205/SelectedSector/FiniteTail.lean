import SelectedSector.SharpClock
import SelectedSector.SignedWords
import SelectedSector.TransferTail

/-! A test on finite words for the signed remainder, with slack
outside the cutoff and period limits. Both amplitudes and the
integer damping order are fixed before the scale and energy. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {W : Type}
    (F : ContinuumFields S.resolution (Bool × W))
variable {D K : Type*} {p : Filter D} {c : D → Filter K}
    {f : D → K → List (ActualGroundAtom F) → ℂ}
    (r : ℕ → List (ActualGroundAtom F))

def FiniteTail (p : Filter D) (c : D → Filter K) (f : D → K → List (ActualGroundAtom F) → ℂ)
    (r : ℕ → List (ActualGroundAtom F)) (x : Spatial) (q : Lists F) (w : ℝ → W) : Prop :=
  ∃ (m : ℕ) (b δ : ℝ), 0 ≤ b ∧ 0 < δ ∧ ∀ᶠ t in atTop,
    ∃ (σ : ℝ) (h : 0 < σ) (φ : ContDiffBump (0:ℝ)),
      6*(σ+φ.rOut) < ‖Real.exp (-t) • (-x) - Real.exp (-t) • x‖ ∧
      ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∃ᶠ j in atTop,
        ClockPositive p c f r (weights m (1+(n:ℝ))) (differenceList F q w t h j)
          (b * Real.exp (-δ*t) + ε)

variable {F} (u : WordLimits F p c f)
    (hd : Dense (↑(Submodule.span ℂ (range fun i => value F (r i))) : Set H))
    (τ : Translates S F) (hv : S.cut 0 F.vacuum = F.vacuum)
    {x : Spatial} {q : Lists F} {w : ℝ → W} {A : EnergyPair.Probes S}
    (v : represents F q A)

include u hd τ hv v in
theorem WordLimits.tail (e : FiniteTail F p c f r x q w) : CommonEstimate F x A w := by
  obtain ⟨m,b,δ,hb,hδ,h⟩ := e
  refine ⟨m,b,δ,hδ,h.mono fun t a => ?_⟩
  obtain ⟨σ,hσ,φ,hs,hc⟩ := a
  refine ⟨σ,hσ,φ,hs,fun n ε hε => (hc n ε hε).mono fun j hj => ?_⟩
  exact u.cut r (weights m (1+(n:ℝ))) _ hd τ hv (v.difference F w t hσ j)
    (add_pos_of_nonneg_of_pos (mul_nonneg hb (Real.exp_pos _).le) hε) hj

include u hd τ hv v in
theorem WordLimits.tail_iff [p.NeBot] [∀ d, (c d).NeBot] :
    FiniteTail F p c f r x q w ↔ CommonEstimate F x A w := by
  refine ⟨u.tail r hd τ hv v,fun e => ?_⟩
  obtain ⟨m,b,δ,hδ,h⟩ := e
  refine ⟨m,|b|,δ,abs_nonneg _,hδ,h.mono fun t a => ?_⟩
  obtain ⟨σ,hσ,φ,hs,hc⟩ := a
  refine ⟨σ,hσ,φ,hs,fun n ε hε => (hc n ε hε).mono fun j hj => ?_⟩
  apply (u.exact r _ _ hd τ hv (v.difference F w t hσ j)
    (add_pos_of_nonneg_of_pos (mul_nonneg (abs_nonneg b) (Real.exp_pos _).le) hε)).2
  exact hj.trans (add_le_add (mul_le_mul_of_nonneg_right (le_abs_self b) (Real.exp_pos _).le) le_rfl)

#print axioms XuGap.SelectedSector.FiniteTail
#print axioms XuGap.SelectedSector.WordLimits.tail
#print axioms XuGap.SelectedSector.WordLimits.tail_iff
end XuGap.SelectedSector
