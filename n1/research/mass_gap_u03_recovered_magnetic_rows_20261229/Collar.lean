import Recovered.Wilson

/-! Check each plaquette in both original patches against the same physical collar. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
open XuGap.MagneticFock947
open Filter Topology MeasureTheory
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualStationaryReflectedGraphRegistration948
open XuGap.ActualMagneticGraphProjector
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {p : PatchChoice} {S : MagneticScales} {d : Caps}
variable {a r J D e W b : ℝ} {U V : Config S.n}
variable {t : Scale p S d a r J D e W} {z : Table d S.n a}
variable {q : U ∈ patch (reference p.s.ε S.n) ((S.n:ℝ)⁻¹^4)}
variable {h : V ∈ patch 1 ((S.n:ℝ)⁻¹^2)}
open XuGap.NativePTransitions947 (Mat)
open scoped Matrix.L2OpNorm
variable {G B β : ℝ}

def radius (s : Selection) := max (markPrice s) 4

theorem magnetic_chords (f : radius p.s*(S.n:ℝ)⁻¹^2 ≤ 1/960)
    (q : U ∈ patch (reference p.s.ε S.n) ((S.n:ℝ)⁻¹^4)) : goodChords U (radius p.s) := by
  refine ⟨f,?_⟩
  intro x i j ne
  exact ((patch_bound p.s.ε).choose_spec.2 _ U q x i j ne).trans
    (mul_le_mul_of_nonneg_right ((le_max_left (chartPrice p.s) 1).trans
      (le_max_left (markPrice p.s) 4)) (sq_nonneg _))

theorem flat_chords (f : radius p.s*(S.n:ℝ)⁻¹^2 ≤ 1/960)
    (h : V ∈ patch 1 ((S.n:ℝ)⁻¹^2)) : goodChords V (radius p.s) := by
  refine ⟨f,?_⟩
  intro x i j _
  exact (flat_plaquette h x i j).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

theorem collar_late (p : PatchChoice) (B : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ i : ℕ, ((32*3^i:ℕ):ℝ) ≤ B*blockRadius x →
      ∀ S : MagneticScales, S.n = 32*3^i*3^(periodIndex x i) →
        radius p.s*(S.n:ℝ)⁻¹^2 ≤ 1/960 := by
  obtain ⟨n,d⟩ := gauge_after (radius p.s)
  filter_upwards [period_delay B 0,target_tendsto.eventually (eventually_ge_atTop (n:ℝ))]
    with x t l
  intro i b S e
  have u := l.trans (terminal_side (t i b)).1
  rw [← e] at u
  exact d S.n (by exact_mod_cast u)

theorem uniform_field (t : Scale p S d a r J D e W) (z : Table d S.n a)
    (h : small U (radius p.s*(S.n:ℝ)⁻¹^2)) :
    stable z.action U (d.scalar * radius p.s ^ 2) :=
  stable_both z.action z.conjugate (z.support.pos.le.trans z.support.scalar)
    (double_raise t.late z.support.scalar) (le_trans (le_max_right _ _) (le_max_left _ _)) h

#print axioms XuGap.MagneticGrid.Recovered.radius
#print axioms XuGap.MagneticGrid.Recovered.magnetic_chords
#print axioms XuGap.MagneticGrid.Recovered.flat_chords
#print axioms XuGap.MagneticGrid.Recovered.collar_late
#print axioms XuGap.MagneticGrid.Recovered.uniform_field

end XuGap.MagneticGrid.Recovered
end
