import ForestLaw

/-! # Iteration of the actual marked slots, keeping their common normalization -/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.Wilson YM.Tree MeasureTheory
open YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.CF.Dial YM.CF.Phase
open YM.CF.Tulip YM.CF.Rush YM.CF.Peaks YM.CF.Paige YM.CF.Brace YM.CF.Spire
open YM.CF.Scroll YM.CF.Drapes YM.CF.Fir YM.CF.Tenant YM.CF.Skye YM.CF.Scree
open YM.Push.SectorMeasure (Chi)
open scoped Matrix.Norms.L2Operator Matrix InnerProductSpace
noncomputable section
attribute [local instance] opCStarAlgebra

abbrev OrbitVector (n : Side) := Orbit n → Phys n

def orbitValue {n : Side} (v : OrbitVector n) := ∫ u, beamZ n (v u) ∂city n

variable {B : Side} (a : ℕ → Side)
    (step : ∀ i, OrbitVector (mid (a (i+1)) B) → OrbitVector (mid (a i) B))

/-- Compose from the finer level k down to the specified level i. -/
def descend (i : ℕ) : ∀ k, OrbitVector (mid (a k) B) → OrbitVector (mid (a i) B)
  | 0, v => if h : 0 = i then h ▸ v else 0
  | k+1, v => if h : k+1 = i then h ▸ v else descend i k (step k v)

theorem descend_self (i : ℕ) (v : OrbitVector (mid (a i) B)) : descend a step i i v = v := by
  cases i <;> simp [descend]

theorem descend_step {i k : ℕ} (h : i ≤ k) (v : OrbitVector (mid (a (k+1)) B)) :
    descend a step i (k+1) v = descend a step i k (step k v) := by
  rw [descend,dif_neg (by omega)]

theorem descend_recurrence {i k : ℕ} (h : i < k) (v : OrbitVector (mid (a k) B)) :
    descend a step i k v = step i (descend a step (i+1) k v) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [descend_step a step (Nat.le_of_lt_succ h)]
    rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl | hi
    · rw [descend_self,descend_self]
    · rw [descend_step a step hi]
      exact ih hi _

theorem descend_reading {i k : ℕ} (h : i ≤ k)
    (hs : ∀ j < k, ∀ W, RG.Envelope W →
      RG.Envelope (step j W) ∧ orbitValue (step j W) = orbitValue W)
    (v : OrbitVector (mid (a k) B)) (hv : RG.Envelope v) :
    RG.Envelope (descend a step i k v) ∧ orbitValue (descend a step i k v) = orbitValue v := by
  induction k with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero h
    rw [descend_self]
    exact ⟨hv,rfl⟩
  | succ k ih =>
    rcases h.eq_or_lt with rfl | h
    · rw [descend_self]
      exact ⟨hv,rfl⟩
    have hg := hs k (Nat.lt_succ_self _) v hv
    rw [descend_step a step (Nat.le_of_lt_succ h)]
    obtain ⟨ha,he⟩ := ih (Nat.le_of_lt_succ h)
      (fun j hj => hs j (Nat.lt_succ_of_lt hj)) (step k v) hg.1
    exact ⟨ha,he.trans hg.2⟩

end
end Paper.Occupied
