import TimeForms.Bump

/-! Strict time ordering is open. A common ball supplies ordered product tests. -/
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

def chron (x : Fin k → E4) : Prop := ∀ i j, i < j → x i 0 < x j 0

theorem chron.injective (h : chron x) : Injective x := by
  have g : StrictMono (fun j => x j 0) := fun i j e => h i j e
  exact fun _ _ e => g.injective (congrArg (fun p : E4 => p 0) e)

theorem chron.near (h : chron x) : ∀ᶠ y in 𝓝 x, chron y := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases e : i < j
  · have p : IsOpen {y : Fin k → E4 | y i 0 < y j 0} :=
      isOpen_lt (by fun_prop) (by fun_prop)
    filter_upwards [p.mem_nhds (h i j e)] with y a _
    exact a
  exact Eventually.of_forall fun y g => (e g).elim

theorem near_time (hε : 0 < ε) (h : ∀ y ∈ Metric.ball x ε, chron y) :
    TimeOrdered (fun j => localTest (x j) hε) := by
  refine ⟨fun _ => localTest_compact _ _,?_⟩
  intro i j e p hp q hq
  let y := Function.update (Function.update x i p) j q
  have f : y i = p := by simp [y,ne_of_lt e]
  have g : y j = q := by simp [y]
  have b : y ∈ Metric.ball x ε := by
    apply (dist_pi_lt_iff hε).mpr
    intro l
    by_cases a : l = i
    · subst l
      rw [f]
      exact localTest_in _ hε hp
    by_cases a' : l = j
    · subst l
      rw [g]
      exact localTest_in _ hε hq
    simp [y,a,a',hε]
  simpa only [f,g] using h y b i j e

theorem chron.point (c : chron x) (a : FieldNodes.PointClauses S P o) (A : Fin k → Label) :
    ContinuousAt (fun y => P k y A) x :=
  ((a.smooth _ _).continuousOn _ c.injective).continuousAt
    (c.near.mono fun _ t => t.injective)

#print axioms TimeForms.chron
#print axioms TimeForms.chron.injective
#print axioms TimeForms.chron.near
#print axioms TimeForms.near_time
#print axioms TimeForms.chron.point

end TimeForms
end
