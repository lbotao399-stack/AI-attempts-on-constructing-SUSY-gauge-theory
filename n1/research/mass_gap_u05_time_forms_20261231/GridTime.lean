import TimeForms.Pushed

/-! Exact site moves and half-period moves. The Euclidean time axis has lattice index three. -/
noncomputable section
namespace TimeForms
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
variable {G : Set Label}
open MassBridge
variable {o : FieldNodes.Ops} {P : FieldNodes.Points}

def fits (tr : Trajectory) (N : ℕ) (t : ℝ) : Prop := ∃ d : ℤ, tr.a N * d = t

theorem fits_neg {t : ℝ} (h : fits tr N t) : fits tr N (-t) := by
  obtain ⟨d,rfl⟩ := h
  exact ⟨-d, by simp⟩

theorem fits_nat {t : ℝ} (h : fits tr N t) (j : ℕ) : fits tr N (j*t) := by
  obtain ⟨d,rfl⟩ := h
  exact ⟨j*d,by push_cast; ring⟩

theorem grid_fits (g : Grid D) : ∀ᶠ N in atTop, fits tr N D.a₀ := by
  filter_upwards [g.sites] with N e
  obtain ⟨q,hq⟩ := e
  exact ⟨q,by rw [hq];push_cast;ring⟩

theorem grid_halves (g : Grid D) :
    ∀ᶠ i in atTop, ∃ H : ℕ, tr.side i / 2 = H * D.a₀ := by
  obtain ⟨m,_,h⟩ := g.cells 0
  filter_upwards [h] with i e
  obtain ⟨H,hH⟩ := e
  exact ⟨2*H*m,by rw [hH];push_cast;ring⟩

theorem move_corr (R : Renormalization tr) {t : ℝ} (h : fits tr N t)
    (a : box tr i w) (b : box tr i (pushed t w)) :
    corrAO R i N (pushed t w) = corrAO R i N w := by
  obtain ⟨d,rfl⟩ := h
  unfold pushed at *
  rw [← vec_ray] at b ⊢
  exact step_corr R N _ a b

#print axioms TimeForms.fits
#print axioms TimeForms.fits_neg
#print axioms TimeForms.fits_nat
#print axioms TimeForms.grid_fits
#print axioms TimeForms.grid_halves
#print axioms TimeForms.move_corr

end TimeForms
end
