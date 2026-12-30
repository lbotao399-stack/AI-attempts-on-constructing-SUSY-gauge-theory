import XuGap.TransportMoving
import XuGap.TransportPowerTail

/-! One probe controls every mass below it via two real evaluations per mass. -/
noncomputable section
namespace XuGap.LocalIndex
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory XuGap.WardImbalance XuGap.WardDefect
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea

def edgeTests (r : XuGap.ActualU1FiniteRegulator) (m M : ℝ) (A B : ℂ) (F : ℝ) :=
  residual r m A B ((m/M)^2) F (Real.log (M/m)) ∧
  residual r m A B ((m/M)^2) F ((-Real.log (M/m):ℝ):ℂ)

def priceAll (C F : ℝ) := 2 * Real.exp (2*C + F)

def allSectors (r : XuGap.ActualU1FiniteRegulator) (m M P : ℝ) :=
  charged r m (Real.log (M/m)) ≤ P ∧
  (∀ n : ℕ, 1 - window r m (segment n) ≤ P * (m/M) ^ (((n:ℝ)+1)/2)) ∧
  (∀ k : ℕ, 1 - window r m (segment (4*k+3)) ≤ P * ((m/M)^2)^(k+1))

theorem all_sectors {r : XuGap.ActualU1FiniteRegulator} {m M C F : ℝ} {A B : ℂ}
    (hm : 0 < m) (h : m ≤ M) (ha : |A.re| ≤ C) (hb : |B.re| ≤ C)
    (hz : edgeTests r m M A B F) :
    allSectors r m M (priceAll C F) := by
  obtain ⟨_, h₁, hx, hy⟩ := move_to_edge m hm h
  have hc := (charged_pair r m hm (Real.log (M/m))).trans
    (response_pair r m hm (sq_nonneg (m/M)) h₁ ha hb hx hy hz.1 hz.2)
  exact ⟨hc, uniform_sectors r m hm h hc, four_sectors r m hm h hc⟩

def oneProbe : Prop :=
  ∀ (r : XuGap.ActualU1FiniteRegulator)
    (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (base : Ω → r.gaugeConfig) (L : ℕ → Level Ω) (n J : ℕ) (A B : ℂ) (M D E : ℝ),
    0 < M → 0 ≤ D → MeasurePreserving base μ (law r M) →
    Tests μ L n → (∀ᵐ x ∂μ, chain L n x (indexValue r (base x)) J) →
    sampleBounds r M A B D (spacing J) (tones J) →
    residual r M A B 1 E rayShift → residual r M A B 1 E ((-rayShift:ℝ):ℂ) →
    |A.re| ≤ rayPrice J D E ∧ |B.re| ≤ rayPrice J D E ∧
    ∀ m F : ℝ, 0 < m → m ≤ M → edgeTests r m M A B F →
      allSectors r m M (priceAll (rayPrice J D E) F)

theorem from_probe : oneProbe := by
  intro r Ω _ μ _ base L n J A B M D E hM hd hp h hc hz ha hb
  have hw := actual_window hM hp h hc
  have hs := real_parts r M hM hw hd hz ha hb
  exact ⟨hs.1, hs.2, fun _ _ hm hh he => all_sectors hm hh hs.1 hs.2 he⟩

#print axioms XuGap.LocalIndex.edgeTests
#print axioms XuGap.LocalIndex.priceAll
#print axioms XuGap.LocalIndex.allSectors
#print axioms XuGap.LocalIndex.all_sectors
#print axioms XuGap.LocalIndex.oneProbe
#print axioms XuGap.LocalIndex.from_probe

end XuGap.LocalIndex
end
