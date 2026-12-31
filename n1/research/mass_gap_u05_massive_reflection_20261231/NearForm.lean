import MassBridge.ZeroTime

/-! Entrywise comparison at a fixed period transports approximate positivity without estimating the size of either matrix. -/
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
open LatticeDag.Symmetry LatticeDag.OneMap
variable {R : Renormalization tr} {y : ℕ → ℕ → Label → Test → ℂ}
variable {u v : Word} {p c : ℕ → ℕ} {B : ℕ → Schwinger} {S : Schwinger}
variable {G : Set Label} {A : Fin k → Fin k → ℂ}

theorem pass_form {X Y : ℕ → Fin k → Fin k → ℂ}
    (h : ∀ x y, Tendsto (fun N => X N x y - Y N x y) atTop (𝓝 0))
    (a : Fin k → ℂ) (q : ∀ η : ℝ, 0 < η → ∀ᶠ N in atTop, CloseForm (X N) a η)
    (η : ℝ) (e : 0 < η) : ∀ᶠ N in atTop, CloseForm (Y N) a η := by
  have u := quadratic_limit (M:=fun N x y => X N x y - Y N x y)
      (L:=fun _ _ => 0) h a
  simp only [quadratic,mul_zero,Finset.sum_const_zero,mul_sub,Finset.sum_sub_distrib] at u
  have g : Tendsto (fun N => quadratic a (X N) - quadratic a (Y N)) atTop (𝓝 0) := u
  filter_upwards [q _ (half_pos e),Metric.tendsto_nhds.mp g _ (half_pos e)] with N b v
  obtain ⟨r,hr,t⟩ := b
  refine ⟨r,hr,(norm_sub_le_norm_sub_add_norm_sub _ (quadratic a (X N)) _).trans ?_⟩
  rw [norm_sub_rev]
  rw [dist_zero_right] at v
  linarith

def zeroMatrix (D : Notes tr) (i N : ℕ) (μ : Fin 4) (W : Fin k → Word) :=
  fun x y => wordO D.R D.z i N (doubled D μ (W x) (W y))

def PeriodAgreement (D D₀ : Notes tr) : Prop :=
  ∀ᶠ i in atTop, ∀ (μ : Fin 4) (δ : ℝ), 0 < δ → ∀ u v,
    Strict tr i μ δ D₀.G u → Strict tr i μ δ D₀.G v →
    Tendsto (fun N => kernel D i μ N u v - wordO D₀.R D₀.z i N (doubled D₀ μ u v))
      atTop (𝓝 0)

#print axioms MassBridge.pass_form
#print axioms MassBridge.zeroMatrix
#print axioms MassBridge.PeriodAgreement

end MassBridge
end
