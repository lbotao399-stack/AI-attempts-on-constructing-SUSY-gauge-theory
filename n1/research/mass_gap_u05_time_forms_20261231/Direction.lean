import TimeForms.Neighborhood

/-! A real test direction detects any nonzero value of a continuous kernel. -/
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
variable {σ : Trajectory} {T : Renormalization σ} {s t M : ℝ}
variable {K : Set ℝ} {f : Fin k → Test} {A : Fin k → Label} {d : Fin k → ℝ}
variable {x : Fin k → E4} {ε : ℝ}

theorem direction (a : FieldNodes.PointClauses S P o) (h : chron x) (e : P k x A ≠ 0) :
    ∃ (c : ℂ) (ε : ℝ), 0 < ε ∧
      ∀ y ∈ Metric.ball x ε, chron y ∧ 0 < (c * P k y A).re := by
  let c := star (P k x A)
  have hc : 0 < (c * P k x A).re := by
    rw [mul_comm,show c = star (P k x A) by rfl,Complex.star_def,
      Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr e)
  have t : ContinuousAt (fun y => (c * P k y A).re) x :=
    Complex.continuous_re.continuousAt.comp (continuousAt_const.mul (h.point a A))
  obtain ⟨ε,hε,d⟩ := Metric.mem_nhds_iff.mp (h.near.and (t.eventually (lt_mem_nhds hc)))
  exact ⟨c,ε,hε,fun _ b => d b⟩

def localProduct (x : Fin k → E4) (hε : 0 < ε) (y : Fin k → E4) :=
  ∏ j, localTest (x j) hε (y j)

theorem localProduct_center (x : Fin k → E4) (hε : 0 < ε) : localProduct x hε x = 1 := by
  simp [localProduct,localTest_one]

theorem localProduct_nonneg (x y : Fin k → E4) (hε : 0 < ε) :
    ∃ r : ℝ, 0 ≤ r ∧ localProduct x hε y = (r : ℂ) := by
  refine ⟨∏ j, bump (x j) hε (y j), Finset.prod_nonneg fun j _ => (bump (x j) hε).nonneg,?_⟩
  simp [localProduct,localTest_value]

theorem localProduct_in {y : Fin k → E4} (hε : 0 < ε) (h : localProduct x hε y ≠ 0) :
    y ∈ Metric.ball x ε :=
  (dist_pi_lt_iff hε).mpr fun j => localTest_in _ hε
    (subset_tsupport (localTest (x j) hε) (Finset.prod_ne_zero_iff.mp h j (Finset.mem_univ _)))

#print axioms TimeForms.direction
#print axioms TimeForms.localProduct
#print axioms TimeForms.localProduct_center
#print axioms TimeForms.localProduct_nonneg
#print axioms TimeForms.localProduct_in

end TimeForms
end
