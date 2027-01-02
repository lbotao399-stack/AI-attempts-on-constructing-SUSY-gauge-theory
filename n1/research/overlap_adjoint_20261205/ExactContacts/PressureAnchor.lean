import ExactContacts.PressureVariation

/-!
# An explicit coupling scale for the uncentered ratio on the full closed interval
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

theorem price_ratio (b : Geometry) (a : 2 ≤ x) (e : x ≤ β) {u : ℝ}
    (k : u ≤ 1/2) (j : |t| ≤ radius b.n x u / 2) (v : |t| ≤ (radius b.n x u)^2)
    (p : 0 ≤ C) (w : ∀ P, x/2 * mean P b.n (x/2) ≤ C*(b.n:ℝ)^4) :
    |Real.log (ratio b.n (β+t))-Real.log (ratio b.n β)| ≤ 4*C*u^2 := by
  have h := radius_small b.n a k
  have z := (abs_le.mp j).1
  have q : 0 < x := by linarith only [a]
  have y := log_pair (β:=β) (t:=t) b (by positivity) (by linarith only [a,e])
    (by linarith only [a,e,h,z]) w
  have d := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right v
    (by positivity : 0 ≤ (b.n:ℝ)^4)) (by positivity : 0 ≤ 2*C)
  rw [radius_power q.le] at d
  apply le_of_mul_le_mul_left _ q
  linarith only [y,d]

theorem pressure_all (F : CouplingFamily) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ᶠ N in atTop, ∀ x ∈ F.I, ∀ u : ℝ, u ≤ 1/2 →
      ∀ t : ℝ, |t| ≤ inner F i N u →
        |Real.log (ratio ((F.tr x).size i N) ((F.tr x).β i N+t)) -
          Real.log (ratio ((F.tr x).size i N) ((F.tr x).β i N))| ≤ C*u^2 := by
  obtain ⟨_,C,_,d,M,g⟩ := physical_range
  obtain ⟨c,q,_,s⟩ := F.rate
  refine ⟨4*C,by positivity,fun i => ?_⟩
  let l := F.tr F.lo
  filter_upwards [Fluctuation.trajectory_size l i M, (running l i).eventually_ge_atTop 2,
    LinkVolume.coupling_window l i] with N m a b
  intro x z u k t j
  have e := (s i N _ ⟨le_rfl,F.lt.le⟩ x z z.1).1
  have y : l.β i N ≤ (F.tr x).β i N := sub_nonneg.mp
    ((mul_nonneg q.le (sub_nonneg.mpr z.1)).trans e)
  unfold Trajectory.size
  rw [common_geometry F x F.lo]
  exact price_ratio (l.lattice i N) a y k (le_min_iff.mp j).1 (le_min_iff.mp j).2 d.le
    (fun P => (g (l.lattice i N) m (l.β i N/2) (by linarith only [a]) (by linarith only [a,b]) P).2)

end TiltLaw

end ExactContacts.Curvature
