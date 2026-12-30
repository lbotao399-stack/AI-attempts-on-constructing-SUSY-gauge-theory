import PositiveMass.Response

/-! A uniform perturbation estimate at the chosen cutoff, with no uniform bound on the shorter words. -/
noncomputable section
namespace PositiveMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact LatticeDag.Ordered
variable {tr : Trajectory} {R : Renormalization tr} {D : Notes tr} {i N n B k : ℕ}
variable {z : ℕ → ℕ → Label → Test → ℂ} {w : Word} {η : ℝ}
open OrderedMass
variable {F : ℝ → Word → ℂ} {m : ℝ} {u : ℂ}

theorem rows_sub {v : Word} (hw : w ∈ rows n B k) (hv : v.Sublist w) :
    v ∈ rows n B k :=
  ⟨hv.length_le.trans hw.1,fun p hp => hw.2 p (hv.subset hp)⟩

theorem rows_one {p : Mark} (hw : w ∈ rows n B k) (hp : p ∈ w) :
    [p] ∈ rows n B k :=
  rows_sub hw (List.singleton_sublist.mpr hp)

theorem stable.move (h : stable F n B k η m) (hw : w ∈ rows n B k)
    (step : ∀ K d : ℝ, 0 ≤ K → 0 ≤ d →
      (∀ p ∈ w, ‖F m [p] - F 0 [p]‖ ≤ d) →
      (∀ v : Word, v.Sublist w → v.length < w.length → ‖F m v‖ ≤ K) →
      ‖u - F m w‖ ≤ price w.length K d) :
    ‖u - F 0 w‖ ≤ η := by
  obtain ⟨K,t,hK,ht,h₁,h₂,hh⟩ := h
  have hK' : 0 ≤ K+1 := by positivity
  have hd : 0 ≤ t+t+t := by positivity
  refine (norm_sub_le_norm_sub_add_norm_sub _ (F m w) _).trans
    ((add_le_add (le_trans (step _ _ hK' hd ?_ ?_) (price_le hK' hd hw.1))
      (hh w hw).2).trans h₂)
  · intro p hp
    exact (hh _ (rows_one hw hp)).2.trans (by linarith)
  · intro v hv _
    have h := hh v (rows_sub hw hv)
    linarith [h.1,h.2,norm_sub_norm_le (F m v) (F 0 v)]

theorem stable.keep (h : stable F n B k η m) (hw : w ∈ rows n B k) :
    ‖F m w - F 0 w‖ ≤ η := by
  refine h.move hw fun K d hK hd _ _ => ?_
  simp only [sub_self, norm_zero]
  exact mul_nonneg hK (sub_nonneg.mpr (one_le_pow₀ (le_add_of_nonneg_right hd)))

#print axioms PositiveMass.rows_sub
#print axioms PositiveMass.rows_one
#print axioms PositiveMass.stable.move
#print axioms PositiveMass.stable.keep

end PositiveMass
end
