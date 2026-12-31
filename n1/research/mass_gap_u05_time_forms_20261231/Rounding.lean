import TimeForms.Stability

/-! Round each component of a real translation down to an allowed lattice shift. -/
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
open LatticeDag.ChargeWitness
variable {Q : LatticeGap.Programme} {E : FieldNodes.Euclid Q} {y₀ : E4}

def steps (tr : Trajectory) (y : E4) (N : ℕ) (μ : Fin 4) : ℤ :=
  ⌊y (μ+1) / tr.a N⌋

def rounding (tr : Trajectory) (y : E4) (N : ℕ) : E4 :=
  latticeVec tr N (steps tr y N) - y

theorem rounding_small (tr : Trajectory) (y : E4) (N : ℕ) (μ : Fin 4) :
    -tr.a N ≤ rounding tr y N μ ∧ rounding tr y N μ ≤ 0 := by
  have a := tr.a_pos N
  have u := (le_div_iff₀ a).mp (Int.floor_le (y μ / tr.a N))
  have v := (div_lt_iff₀ a).mp (Int.lt_floor_add_one (y μ / tr.a N))
  rw [rounding,PiLp.sub_apply,vec_apply,steps,sub_add_cancel]
  constructor <;> linarith

theorem rounding_zero (tr : Trajectory) (y : E4) :
    Tendsto (rounding tr y) atTop (𝓝 0) := by
  have t : Tendsto (fun N μ => rounding tr y N μ) atTop (𝓝 (0 : Fin 4 → ℝ)) := by
    refine tendsto_pi_nhds.mpr fun μ => ?_
    have b := tr.a_lim.neg
    rw [neg_zero] at b
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le b tendsto_const_nhds
      (fun N => (rounding_small tr y N μ).1) (fun N => (rounding_small tr y N μ).2)
  exact ((PiLp.continuous_equiv_symm 2 (fun _ : Fin 4 => ℝ)).tendsto _).comp t

theorem round_test (tr : Trajectory) (y : E4) (N : ℕ) (φ : Test) :
    shiftT (rounding tr y N) (shiftT y φ) = shiftT (latticeVec tr N (steps tr y N)) φ := by
  rw [← slide_eq,slide_add,rounding,sub_add_cancel]

#print axioms TimeForms.steps
#print axioms TimeForms.rounding
#print axioms TimeForms.rounding_small
#print axioms TimeForms.rounding_zero
#print axioms TimeForms.round_test

end TimeForms
end
