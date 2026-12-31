import TimeForms.Maximum

/-! All chords on a finite time mesh hold on a common cutoff tail. -/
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

def tick (d r : ℝ) (j : ℕ) := r + j * d

theorem tick_succ (d r : ℝ) (j : ℕ) : tick d r (j+1) = tick d r j + d := by
  simp [tick,add_mul,add_assoc]

theorem tick_pred (d r : ℝ) {j : ℕ} (e : 0 < j) : tick d r (j-1) = tick d r j - d := by
  rw [eq_sub_iff_add_eq,← tick_succ,Nat.sub_add_cancel e]

theorem mesh (h : WholePeriod D i) (g : Grid D) (e : 0 < δ) {J : ℕ} {r : ℝ}
    (a : ∀ j ≤ J, Strict tr i 0 δ Set.univ (pushed (tick D.a₀ r j) w))
    {η : ℝ} (hη : 0 < η) (k : ℕ) (hk : k ≤ J) :
    ∀ᶠ N in atTop, diag D i N w (tick D.a₀ r k) ≤
      max (diag D i N w r) (diag D i N w (tick D.a₀ r J)) + η * (J:ℝ)^2 := by
  let f (N j : ℕ) := diag D i N w (tick D.a₀ r j)
  have hh : ∀ᶠ N in atTop, ∀ j ∈ Finset.range J, 0 < j →
      2 * f N j ≤ f N (j-1) + f N (j+1) + η := by
    refine (Finset.eventually_all _).mpr ?_
    intro j hj
    rw [Finset.mem_range] at hj
    by_cases v : 0 < j
    · have left := a (j-1) (by omega)
      have right := a (j+1) (by omega)
      rw [tick_pred _ _ v] at left
      rw [tick_succ] at right
      filter_upwards [convex_chord h g e left (a j hj.le) right hη] with N b _
      unfold f
      rwa [tick_pred _ _ v,tick_succ]
    exact Eventually.of_forall fun _ u => (v u).elim
  filter_upwards [hh] with N b
  have z := max_principle hη b k hk
  have y : tick D.a₀ r 0 = r := by simp [tick]
  simpa only [f,y] using z

#print axioms TimeForms.tick
#print axioms TimeForms.tick_succ
#print axioms TimeForms.tick_pred
#print axioms TimeForms.mesh

end TimeForms
end
