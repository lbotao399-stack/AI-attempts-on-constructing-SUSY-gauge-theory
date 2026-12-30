import SectorRunning.Window

/-! The four cyclic pairs use only the two fixed central distances, including the moving gap. -/
noncomputable section
namespace SectorRunning
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
open SectorFourth
variable {V : Six → T.L}

theorem cyclic (a : PairData T V) (hv : ∀ p, V p ∈ T.dim 6) (l : Levels)
    (r : ℕ → ℝ) (hr : ∀ n, |l.d true n / l.d false n| ≤ r n)
    (b : Bool → ℕ → Smears ℂ) (hs : ∀ f n, Encloses a (r n) (l.d f n) (b f n))
    (hb : ∀ f, SmearLimit (b f)) : LogRunning T := by
  have h0 (n : ℕ) : 0 ≤ r n := (abs_nonneg _).trans (hr n)
  apply a.log hv l
  · exact window_limit (hs false) (hb false) true (fun _ => 0)
      (fun n => 2 * l.d false n) (fun _ => 2) (fun _ => by ring)
      (fun n => by simpa [distance] using h0 n)
  · exact window_limit (hs false) (hb false) false (l.d false)
      (fun n => 2 * l.d false n) (fun _ => 1) (fun _ => by ring)
      (fun n => by simpa [distance] using h0 n)
  · exact window_limit (hs false) (hb false) false (fun _ => 0)
      (fun n => l.d false n + l.d true n) (fun n => 1 + l.d true n / l.d false n)
      (fun n => by rw [sub_zero,l.moving]) (fun n => by simpa [distance] using hr n)
  · exact window_limit (hs true) (hb true) false (l.d false)
      (fun n => l.d false n + l.d true n) (fun _ => 1) (fun _ => by ring)
      (fun n => by simpa [distance] using h0 n)

#print axioms SectorRunning.cyclic

end SectorRunning
end
