import OrbitNorm

/-! # Total variation along the full orbit recursion -/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.Wilson MeasureTheory Filter
open YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.CF.Dial YM.CF.Phase
open YM.CF.Tulip YM.CF.Rush YM.CF.Peaks YM.CF.Paige YM.CF.Brace YM.CF.Spire
open YM.CF.Scroll YM.CF.Drapes YM.CF.Fir YM.CF.Tenant YM.CF.Skye YM.CF.Scree
open ConnectedCutoff
open scoped Matrix.Norms.L2Operator Matrix InnerProductSpace
noncomputable section
attribute [local instance] opCStarAlgebra componentOrder
variable {B L : Side} {j r : ℕ}
variable {o : Odd L.val} {Y : Pricing j L o (Vault.Thread j)} {δ d e : ℝ}
variable (P : Grasp Y B δ) (a : ℕ → Side)
    (step : ∀ i, OrbitVector (mid (a (i+1)) B) → OrbitVector (mid (a i) B))
    (clip : RG.Clip) (β : ℝ) (q : RG.BudgetPoint) (k : ℕ)

variable {A : Orbit (mid (a k) B) → Pane (mid (a k) B)}
    (hr : Roof (mid (a k) B) d e r A) (ht : q.threshold ≤ d) (hu : d ≤ e) (he : e ≤ δ)
    (hs : P.roundZ ≤ (mid (a k) B).val)
    (hf : ∀ i < k, ∀ W, RG.Envelope W →
      RG.Envelope (step i W) ∧ orbitNorm (step i W) ≤ orbitNorm W)
    {i : ℕ} (hi : i ≤ k)

include hi hf in
theorem descend_norm (v : OrbitVector (mid (a k) B)) (hv : RG.Envelope v) :
    RG.Envelope (descend a step i k v) ∧ orbitNorm (descend a step i k v) ≤ orbitNorm v := by
  induction k with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hi
    rw [descend_self]
    exact ⟨hv,le_rfl⟩
  | succ k ih =>
    rcases hi.eq_or_lt with rfl | h
    · rw [descend_self]
      exact ⟨hv,le_rfl⟩
    have hg := hf k (Nat.lt_succ_self _) v hv
    rw [descend_step a step (Nat.le_of_lt_succ h)]
    obtain ⟨ha,he⟩ := ih (fun j hj => hf j (Nat.lt_succ_of_lt hj))
      (Nat.le_of_lt_succ h) (step k v) hg.1
    exact ⟨ha,he.trans hg.2⟩

include hr ht hu he hs hf hi in
theorem orbit_variation {O : GaugeField (Domain (a k) B) → Grassmann (mid (a k) B)}
    (ho : Tame O) :
    orbitNorm (downMark P a step clip β q k i O) ≤ orbitNorm (orbitMark P clip β O q.threshold) :=
  (descend_norm a step k hf hi _ (orbitMark_envelope P clip β hr ht hu he hs ho)).2

end
end Paper.Occupied
