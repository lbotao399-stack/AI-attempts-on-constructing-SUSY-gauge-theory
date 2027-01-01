import MassBridge.MovingMatter

/-! A product difference gains one power per derivative on the massive expectation. Degree and coefficient costs stay fixed. -/
noncomputable section
namespace MassBridge
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate ComplexOrder
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords ThermalWords BoundaryWords
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualMicroscopicRowsU01 LatticeDag.Periodic
open LatticeDag.BoundsSplit LatticeDag.OneMap
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {U : Config n}
variable {β u m s r t η : ℝ} {a : Fin 4} {d : ℕ}
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
open LatticeMove
variable {M : ℕ → ℝ} {K : Label → ℕ} {V : Label} {b j : ℕ}
open GoT
variable {w p q : Word} {A B L : SeriesWord} {j' : ℕ}

def tailDiff (D : Notes tr) (i : ℕ) (μ : Fin 4) (A B : SeriesWord) :=
  floating D i μ (A ++ progressed B) - floating D i μ (A ++ B)

theorem tail_step (h : Conventions D) (i : ℕ) (μ : Fin 4) (A B : SeriesWord) (u : ShiftedMark) :
    tailDiff D i μ A (u::B) =
      floating D i μ (A ++ differ u :: progressed B) + tailDiff D i μ (A ++ [u]) B := by
  funext N j
  let v := PairedWords.delta tr μ N
  have t := mass_sub h i N u.base.1 (sampled v (j+1) u).2 (sampled v j u).2
    (BoundaryWords.shifted v j A) (BoundaryWords.shifted v j (progressed B))
  simp only [tailDiff,floating,Pi.sub_apply,Pi.add_apply,List.append_assoc,
    List.singleton_append,show progressed (u::B) = advanceMark u :: progressed B from rfl,
    BoundaryWords.shifted,List.map_append,List.map_cons,sample_sub,sampled_step]
  simp only [BoundaryWords.shifted,sampled,v] at t
  simp only [sampled]
  rw [t]
  abel

theorem tail_gain (h : Conventions D) (i : ℕ) (μ : Fin 4) (k : ℕ) (K : Label → ℕ)
    (step : ∀ L : SeriesWord, Gain tr (costOf K L) (depth L + k) (iterDiff k (floating D i μ L)))
    (A B : SeriesWord) :
    Gain tr (costOf K (A ++ B)) (depth (A ++ B) + (k+1))
      (iterDiff k (tailDiff D i μ A B)) := by
  induction B generalizing A with
  | nil =>
    rw [tailDiff,show progressed [] = [] from rfl,sub_self]
    exact iter_nil _ _ _ _
  | cons u B ih =>
    rw [tail_step h,iter_add]
    apply Gain.add
    · have e := step (A ++ differ u :: progressed B)
      rwa [cost_step,depth_step,add_assoc,add_comm 1 k] at e
    · have e := ih (A ++ [u])
      rwa [List.append_assoc,List.singleton_append] at e

theorem norm_gains (h : Conventions D) (p : Norms D i μ K) (k : ℕ) (L : SeriesWord) :
    Gain tr (costOf K L) (depth L + k) (iterDiff k (floating D i μ L)) := by
  induction k generalizing L with
  | zero => exact p L
  | succ k ih =>
    rw [iterDiff,float_shift]
    exact tail_gain h i μ k K ih [] L

#print axioms MassBridge.tailDiff
#print axioms MassBridge.tail_step
#print axioms MassBridge.tail_gain
#print axioms MassBridge.norm_gains

end MassBridge
end
