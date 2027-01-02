import ExactContacts.PressureLimit

/-!
# One null set and one sequence work for all trajectories within the prescribed tolerance
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

attribute [local instance] linkProb
namespace TiltLaw

variable {P : Bool} (l : TiltLaw n P) {x y h : ℝ}

variable {ε : ℝ}

open LatticeDag.Energy

theorem pressure_tends (F : CouplingFamily) {s : ℕ → ℕ} (a : Tendsto s atTop atTop)
    (b : x ∈ F.I) (i : ℕ) {t : ℕ → ℝ}
    (w : ∀ᶠ j in atTop, |t j| ≤ inner F i (s j) (1/(j+1:ℝ))) :
    Tendsto (fun j => Real.log (ratio ((F.tr x).size i (s j)) ((F.tr x).β i (s j)+t j)) -
      Real.log (partitionRatio (F.tr x) i (s j))) atTop (𝓝 0) := by
  obtain ⟨C,_,e⟩ := pressure_all F
  have k := (inverse_summable.mul_left C).tendsto_atTop_zero
  refine Metric.tendsto_nhds.mpr fun ε u => ?_
  filter_upwards [a.eventually (e i),w,inverse_late,k.eventually (gt_mem_nhds u)] with j g y v d
  rw [Real.dist_eq,sub_zero]
  exact (g x b _ v.2 _ y).trans_lt d

theorem shifted_choice (F : CouplingFamily) (R : ℕ → ℝ) :
    ∃ (s : ℕ → ℕ) (k : StrictMono s), ∀ᵐ x ∂volume.restrict F.I,
      ∀ (p : ℕ → ℕ) (b : StrictMono p) (u : Trajectory),
      let tr := (F.tr x).sub p s b k
      u.lattice = tr.lattice → u.side = tr.side →
      (∀ i, ∀ᶠ j in atTop, |u.β i j - tr.β i j| ≤ |R j| / (tr.size i j:ℝ)^4) →
        (Choice u ↔ Choice tr) := by
  obtain ⟨s,k,y⟩ := joint_cut F (fun j => max 1 |R j|)
  refine ⟨s,k,?_⟩
  filter_upwards [control F k.tendsto_atTop inverse_late inverse_summable,
    ae_restrict_mem measurableSet_Icc] with x t z
  intro p b u tr e g h
  let δ := fun i j => u.β i j - tr.β i j
  have v (i : ℕ) : ∀ᶠ j in atTop, |δ i j| ≤ inner F (p i) (s j) (1/(j+1:ℝ)) := by
    filter_upwards [h i,eventually_ge_atTop (p i)] with j a q
    refine a.trans ?_
    change |R j| / ((F.tr x).size (p i) (s j):ℝ)^4 ≤ _
    rw [size_common F x F.lo]
    exact (div_le_div_of_nonneg_right (le_max_right 1 _) (by positivity)).trans
      (contains_step _ (le_max_left _ _) (y j (p i) q))
  apply choice_equivalent
  · intro i
    have r := pressure_tends F k.tendsto_atTop z (p i) (t:=δ i) (v i)
    refine r.congr' (.of_forall fun j => ?_)
    change Real.log (ratio (tr.size i j) (tr.β i j + (u.β i j - tr.β i j))) - _ = _
    simp only [add_sub_cancel,partitionRatio,Trajectory.size,e]
    rfl
  intro i
  have r := moved_limit tr i (t:=δ i) (t (p i)) (v i)
  refine r.congr' (.of_forall fun j => ?_)
  simp only [δ,movedEnergy,energy,Trajectory.size,e,g,add_sub_cancel]
  have a : ratio (u.lattice i j).n = ratio (tr.lattice i j).n :=
    congrArg (fun B : Geometry => ratio B.n) (congrFun (congrFun e i) j)
  rw [a]

end TiltLaw

end ExactContacts.Curvature
