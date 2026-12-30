import ThermalWords.DirectionTest
import ThermalWords.SignedCovariance

/-! A sufficient one-sided response test for the mass-zero ordered reflection leaf. Physical pair bounds return the half-step plane to zero. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords
variable {u m β : ℝ} {U : Config n}
variable {L : Config n → ℝ} {f g : Config n → ℂ} {β' t : ℝ}
open LatticeDag.BoundsSplit LatticeDag.OneMap
variable {tr : Trajectory} {i N k : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
open scoped ComplexOrder
variable {d : ℕ} {r : ℝ}

theorem unshift (h : Conventions D) (p : NumberData D z)
    (b : PairBound D i μ (PairedWords.delta tr μ)) (hd : 0 < δ)
    (hw : ∀ j, Strict tr i μ δ D.G (W j)) (hr : 0 < r) :
    ∀ᶠ N in atTop, ∀ x y, ‖actualMatrix D i N μ W x y - shiftMatrix D i N μ W x y‖ ≤ r := by
  simp only [eventually_all]
  intro x y
  have ht := (return_pair h (PairedWords.scalar_continuous p.scalar) b hd (hw x) (hw y)
    (delta_limit tr μ)).norm
  rw [norm_zero] at ht
  exact (ht.eventually (gt_mem_nhds hr)).mono fun _ e => le_of_lt e

def OneSided (D : Notes tr) : Prop :=
  ∀ᶠ i in atTop, ∀ μ, PairBound D i μ (PairedWords.delta tr μ) ∧
    ∀ δ : ℝ, 0 < δ → ∀ (k : ℕ) (W : Fin k → Word),
      (∀ j, Strict tr i μ δ D.G (W j)) → DirectionTest D i μ W

theorem reflection_of_direction (p : NumberData D z) (v : Conventions D)
    (h : OneSided D) : ReflectionPositiveO D := by
  filter_upwards [h] with i hi μ δ hd k W hw c η he
  obtain ⟨b,t⟩ := hi μ
  obtain ⟨r,hr,h1,hb⟩ := small_scale he (show 0 ≤ 2*price c from
    mul_nonneg (by norm_num) (price_nonneg c))
  filter_upwards [unshift v p b hd (W:=W) hw hr,(t δ hd k W hw).shifted p hd hw c hr h1]
    with N hu hn
  obtain ⟨a,ha,he'⟩ := hn
  refine ⟨a,ha,?_⟩
  change ‖quadratic c (actualMatrix D i N μ W) - a‖ ≤ η
  refine (norm_sub_le_norm_sub_add_norm_sub _ (quadratic c (shiftMatrix D i N μ W)) _).trans
    ((add_le_add (form_cost c hu) he').trans ?_)
  linarith

#print axioms ThermalWords.unshift
#print axioms ThermalWords.OneSided
#print axioms ThermalWords.reflection_of_direction

end ThermalWords
end
