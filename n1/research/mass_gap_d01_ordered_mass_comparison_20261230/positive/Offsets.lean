import PositiveMass.Smear
import PositiveMass.Continuity

/-! A scalar needs a bound on each finite lattice only. Fixed linear readings always qualify. -/
noncomputable section
namespace PositiveMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact LatticeDag.Ordered
variable {tr : Trajectory} {R : Renormalization tr} {D : Notes tr} {i N n B k : ℕ}
variable {z : ℕ → ℕ → Label → Test → ℂ} {w : Word} {η : ℝ}
open OrderedMass

def LocalScalar (z : Subtraction) : Prop :=
  ∀ i N n B, Box ((fun p : Mark => z i N p.1 p.2) '' panel n B)

theorem zero_scalar : LocalScalar 0 := by
  intro i N n B
  apply (point (0 : ℂ)).mono
  rintro _ ⟨p,_,rfl⟩
  rfl

theorem scalar_of_bound (h : ∀ i N n B, ∃ C : ℝ, ∀ p ∈ panel n B, ‖z i N p.1 p.2‖ ≤ C) :
    LocalScalar z := by
  intro i N n B
  obtain ⟨C,hC⟩ := h i N n B
  apply (disk C).mono
  rintro _ ⟨p,hp,rfl⟩
  exact hC p hp

theorem scalar_of_linear (R : Renormalization tr)
    (L : ∀ i N, (Config (tr.size i N) → Obs (tr.size i N)) →ₗ[ℂ] ℂ) :
    LocalScalar (fun i N V f => L i N (R.smear i N V f)) := by
  intro i N n B
  rw [← Set.image_image (f := fun p : Mark => R.smear i N p.1 p.2)]
  exact (smear_box R i N n B).image (L i N)

def mean (R : Renormalization tr) : Subtraction :=
  fun i N V f => expect (tr.β i N) (tr.m i N) (R.smear i N V f)

theorem mean_scalar (R : Renormalization tr) : LocalScalar (mean R) := by
  have h := scalar_of_linear R fun i N => value (tr.size i N) (tr.β i N) (tr.m i N)
  simp only [value_expect _ _ (good_smear _ _ _ _ _)] at h
  exact h

def meanO (R : Renormalization tr) : Subtraction :=
  fun i N V f => expect (tr.β i N) (tr.m i N) fun U =>
    LatticeDag.Ordered.order (R.smear i N V f U)

theorem ordered_mean_scalar (R : Renormalization tr) : LocalScalar (meanO R) := by
  let O (i N : ℕ) := LatticeDag.Ordered.order (n := tr.size i N) |>.compLeft (Config (tr.size i N))
  have h := scalar_of_linear R fun i N => (value _ (tr.β i N) (tr.m i N)).comp (O i N)
  have hv : ∀ i N V f, O i N (R.smear i N V f) ∈ Compact.Good _ :=
    fun i N V f => good_order (good_smear R i N V f)
  simp only [LinearMap.comp_apply, value_expect _ _ (hv _ _ _ _)] at h
  exact h

#print axioms PositiveMass.LocalScalar
#print axioms PositiveMass.zero_scalar
#print axioms PositiveMass.scalar_of_bound
#print axioms PositiveMass.scalar_of_linear
#print axioms PositiveMass.mean
#print axioms PositiveMass.mean_scalar
#print axioms PositiveMass.meanO
#print axioms PositiveMass.ordered_mean_scalar

end PositiveMass
end
