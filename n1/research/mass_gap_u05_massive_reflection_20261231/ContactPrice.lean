import MassBridge.Cell

/-! A uniformly bounded difference on separated unit tests is enough for the two compactness bounds. Both fields use the same mass. -/
noncomputable section
namespace MassBridge
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact
open LatticeDag.Exchange PairedWords BoundaryWords LatticeMove
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {V : Label} {w : Word}
variable {R : Renormalization tr} {y : ℕ → ℕ → Label → Test → ℂ}

def Price (R : Renormalization tr) (y : ℕ → ℕ → Label → Test → ℂ) (D : Notes tr) : Prop :=
  ∀ (𝓥 : Finset Label) (k : ℕ) (ρ ε : ℝ), (∀ V ∈ 𝓥, V ∈ D.G) → 0 < ε →
    ∃ (r : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ i in atTop, ∀ᶠ N in atTop, ∀ w,
      UnitWord 𝓥 k r ε (Metric.closedBall 0 ρ) w →
        ‖wordVal R y i N w - massWord D i N w‖ ≤ C

theorem contact_price (h : ContactIsLowerN D.G R y (restore D) D.z) :
    Price R y D := by
  obtain ⟨r,h⟩ := h
  intro 𝓥 k ρ ε hv he
  refine ⟨r 𝓥 k,1,zero_le_one,?_⟩
  filter_upwards [h,tr.side_lim.eventually_ge_atTop (2*(ρ+ε))] with i p hi
  filter_upwards [p 𝓥 k ε 1 1 hv he zero_lt_one] with N e w hw
  have ins : Inside tr i ε w := fun p hp x hx μ => by
    have a := hw.supp p hp hx
    rw [mem_closedBall_zero_iff] at a
    have b := PiLp.norm_apply_le x μ
    rw [Real.norm_eq_abs] at b
    linarith
  exact e w ⟨hw.len,hw.label,ins,hw.norm,hw.sep⟩

#print axioms MassBridge.Price
#print axioms MassBridge.contact_price

end MassBridge
end
