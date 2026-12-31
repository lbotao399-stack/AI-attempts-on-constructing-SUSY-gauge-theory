import TrialShift.Predict

/-! Central trial displacements and a signed test for bracketing on the entire window. -/

noncomputable section

open Set Metric
open XuGap.ActualU03FixedTrajectory948 XuGap.ActualU03FitBounds948
open XuGap.ActualU03TrajectoryPacket948 XuGap.ActualU03UniformFit948
open XuGap.ActualStationaryTrialHistory948

namespace TrialShift

variable {n : ℕ} {E : Type*}

def mid (l h : ℝ) : ℝ := (l+h)/2

def target (l h C : ℝ) : ℝ := mid l h + C/2

/-- The two actual top values after one push, before subtracting the same
bare shift. A and B may have different lengths and state spaces. -/
def budget (l h C p q u w : ℝ) : Prop :=
  399*|p-q| + u + w + (h-l) ≤ 200*C

theorem room {l h C x : ℝ} (b : l+C ≤ x) (e : x ≤ h) :
    |x-target l h C| ≤ (h-l-C)/2 := by
  unfold target mid
  rw [abs_le]
  constructor <;> linarith

theorem room' {l h x : ℝ} (b : l ≤ x) (e : x ≤ h) : |x-mid l h| ≤ (h-l)/2 := by
  unfold mid
  rw [abs_le]
  constructor <;> linarith

theorem error {l h C p q u w a b κ x y : ℝ}
    (k : budget l h C p q u w) (s : l+C ≤ x) (e : x ≤ h) (t : l ≤ y) (f : y ≤ h)
    (A : 399 * |a - (p - 2*κ + (x-target l h C))| ≤ u + |x-target l h C|)
    (B : 399 * |b - (q - 2*κ + (y-mid l h))| ≤ w + |y-mid l h|) :
    |a-b-(x-y-C/2)| ≤ C/2 := by
  have r := room s e
  have r' := room' t f
  have ha : ∀ z : ℝ, -|z| ≤ z ∧ z ≤ |z| := fun z => abs_le.mp le_rfl
  have d := ha (p-q)
  have c := ha (a - (p - 2*κ + (x-target l h C)))
  have g := ha (b - (q - 2*κ + (y-mid l h)))
  unfold budget at k
  unfold target at *
  rw [abs_le]
  constructor <;> linarith

end TrialShift

#print axioms TrialShift.room
#print axioms TrialShift.room'
#print axioms TrialShift.error
