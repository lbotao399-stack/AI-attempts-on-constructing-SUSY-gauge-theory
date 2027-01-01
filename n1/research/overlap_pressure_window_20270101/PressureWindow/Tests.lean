import SelectedVacua.Range
import PressureRatio.Equivalence
import VacuumShare.Half

/-! Two tests on the original finite vacua. The row threshold is fixed before the cutoff and used again for the limiting sign. The surviving sets can depend on both indices. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace PressureWindow

open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open PressureRatio SelectedVacua Recon Recon.OnePt
variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C η : ℝ} {u : ℕ → ℝ}

def Band (F : CouplingFamily) (d : ℕ) (C t b : ℝ) (i N : ℕ) : Prop :=
  ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ window F C ∧ b ≤ volume.real E ∧
    ∀ x ∈ E, t * ZP F x (i*d) N ≤ ZA F x (i*d) N

def SignRow (S : Disk F) (d : ℕ) (C B ε t : ℝ) (i : ℕ) : Prop :=
  ∀ x ∈ Ioo F.lo (F.lo+4*C), ∀ c, StrictMono c →
    ∀ H r e, LimitsAt S x (i*d) c H r e → H ≤ B → -e ≤ ε*(1+t*r)

def Pass (S : Disk F) (d : ℕ) (C η B ε : ℝ) (i : ℕ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ -Real.log t / vol S d i ≤ ε ∧ SignRow S d C B ε t i ∧
    ∀ᶠ N in atTop, Band F d C t (η-ε) i N

def Test (S : Disk F) (d : ℕ) (C η : ℝ) : Prop :=
  ∀ B : ℝ, ∀ ε > 0, ∀ᶠ i in atTop, Pass S d C η B ε i

def Covers (S : Disk F) (d : ℕ) (C η : ℝ) (u : ℕ → ℝ) : Prop :=
  Light (vol S d) u ∧ AtScaleSign S d C u ∧ ∀ b < η, RawFloor F d C u b

theorem rescale {B B' ε v t δ : ℝ} {i : ℕ}
    (s : SignRow S d C B ε t i) (b : B' ≤ B) (a : 0 ≤ v)
    (p : 0 < t) (k : δ ≤ 1) (g : ε ≤ v*δ) :
    SignRow S d C B' v (δ*t) i := by
  intro x hx c hc H r e lim cut
  refine (s x hx c hc H r e lim (cut.trans b)).trans ?_
  have h1 := mul_le_mul_of_nonneg_right g (show 0 ≤ 1+t*r by
    exact add_nonneg zero_le_one (mul_nonneg p.le lim.pos.le))
  linarith [mul_le_of_le_one_right a k]

theorem price {V t δ ε : ℝ} (p : 0 < t) (a : 0 < δ)
    (g : -Real.log δ / V ≤ ε) (b : -Real.log t / V ≤ ε) :
    -Real.log (δ*t) / V ≤ 2*ε := by
  rw [Real.log_mul a.ne' p.ne', neg_add,add_div]
  linarith

end PressureWindow

#print axioms PressureWindow.rescale
#print axioms PressureWindow.price
