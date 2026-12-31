import BoundaryWords.SeaTransfer

/-! A real directional upper bound at times chosen on the positive-sea scale suffices for the ordered reflection leaf. -/
noncomputable section
namespace BoundaryWords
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
open ThermalWords
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualMicroscopicRowsU01 LatticeDag.Periodic
variable {a : Fin 4} {x y : Site n} {d k : ℕ} {U V : Config n}
variable {u β s t : ℝ}
open scoped Classical ComplexOrder
open LatticeDag.BoundsSplit LatticeDag.OneMap
variable {tr : Trajectory} {i N : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {r m η : ℝ}

def SeaDirection (D : Notes tr) (i : ℕ) (μ : Fin 4) (W : Fin k → Word) : Prop :=
  ∀ c : Fin k → ℂ, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ᶠ N in atTop,
    ∃ (m u : ℝ) (d : ℕ), SeaGrid D i N μ W r m u d ∧
      (quadratic c (changes D i N μ W u d)).re ≤ r

def SeaTest (D : Notes tr) : Prop :=
  ∀ᶠ i in atTop, ∀ μ, PairBound D i μ (PairedWords.delta tr μ) ∧
    ∀ δ : ℝ, 0 < δ → ∀ (k : ℕ) (W : Fin k → Word),
      (∀ j, Strict tr i μ δ D.G (W j)) → SeaDirection D i μ W

theorem SeaDirection.shifted (h : SeaDirection D i μ W) (p : NumberData D z)
    (hd : 0 < δ) (hw : ∀ j, Strict tr i μ δ D.G (W j)) (c : Fin k → ℂ)
    (hr : 0 < r) (h1 : r ≤ 1) :
    ∀ᶠ N in atTop, CloseForm (shiftMatrix D i N μ W) c ((price c+2)*r) := by
  filter_upwards [boxes tr i,h c r hr h1,face_positive p hd hw,changes_real p hd hw]
    with N hn hv hp g
  obtain ⟨m,u,d,t,v⟩ := hv
  have hu := t.nonneg hr
  exact t.form hn hr h1 ((gram_iff _).mpr (hp u hu d)) c (upper_real (g u hu d c) hr.le v)

theorem reflection_of_sea (p : NumberData D z) (v : Conventions D)
    (h : SeaTest D) : ReflectionPositiveO D := by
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

#print axioms BoundaryWords.SeaDirection
#print axioms BoundaryWords.SeaTest
#print axioms BoundaryWords.SeaDirection.shifted
#print axioms BoundaryWords.reflection_of_sea

end BoundaryWords
end
