import Regularity.WeightedMass

/-!
# Profiles positive even at a boundary point carry a smaller interior disk
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2 fundamental colorBasis)
open Finset

open XuGap.NativeGridCells947 (unitCell unitMeasure unitMeasure_probability)


variable {a x : Vec} {z C L K ε : ℝ} {N : ℕ} {u : Vec → Fiber}

structure DiskLower (f : Vec → ℝ) (L z : ℝ) : Prop where
  nonnegative : ∀ x ∈ unitCell, 0 ≤ f x
  height : 0 < L
  scale : 0 < z
  small : z ≤ 1
  center : ∃ a ∈ box, disk a z ⊆ unitCell ∧ ∀ y ∈ disk a z, L ≤ f y

theorem interior_disk (a : Vec) {U : Set Vec} (o : IsOpen U) (e : a ∈ U) :
    ∃ z : ℝ, 0 < z ∧ z ≤ 1 ∧ disk a z ⊆ U := by
  obtain ⟨r,p,b⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds e)
  refine ⟨min 1 (r^2/4),lt_min zero_lt_one (by positivity),min_le_left _ _,fun x hx => b ?_⟩
  apply Metric.mem_ball.mpr
  refine lt_of_pow_lt_pow_left₀ 2 p.le (lt_of_le_of_lt ((rad_below a x).trans hx) ?_)
  nlinarith [min_le_right (1:ℝ) (r^2/4)]

theorem local_profile {f : Vec → ℝ} (c : Continuous f) (g : ∀ x ∈ unitCell, 0 ≤ f x)
    (t : ∃ x ∈ box, 0 < f x) : ∃ L z, DiskLower f L z := by
  obtain ⟨x,hx,d⟩ := t
  have a : x ∈ closure openCube := cube_closure.symm ▸ hx
  let L := f x/2
  have o : IsOpen {y | L < f y} := isOpen_lt continuous_const c
  obtain ⟨y,p,q⟩ := mem_closure_iff.mp a _ o (half_lt_self d)
  obtain ⟨z,hz,m,r⟩ := interior_disk y (o.inter cube_open) ⟨p,q⟩
  exact ⟨L,z,g,half_pos d,hz,m,y,in_box (cube_subset q),
    fun _ b => cube_subset (r b).2,fun _ b => le_of_lt (r b).1⟩

theorem Estimate.profile_bound (e : Estimate C L N)
    {f : Vec → ℝ} {l : ℝ} (s : DiskLower f l z)
    {F : HCell →ₗ[ℂ] HCell} (w : ∀ X, ∀ᵐ x ∂unitMeasure, F X x = (f x:ℂ) • X x)
    (t : ε ∈ Set.Icc (-1:ℝ) 1) :
    lowerForm (weakSpace ε) F (l * coefficient L N * z^(4*N)) := by
  intro X g
  obtain ⟨u,⟨p,h,r⟩,_⟩ := (weak_regular _ _).mp ((hilbert_weak _ _).mp g)
  obtain ⟨a,b,d,q⟩ := s.center
  have m := e.observe s.scale s.small b t p h
  rw [cell_mass_norm r] at m
  rw [mul_assoc l,mul_assoc l]
  exact (mul_le_mul_of_nonneg_left m s.height.le).trans (local_response r p b s.small d (w X)
    s.nonnegative q)

#print axioms XuGap.MagneticGrid.Regularity.DiskLower
#print axioms XuGap.MagneticGrid.Regularity.interior_disk
#print axioms XuGap.MagneticGrid.Regularity.local_profile
#print axioms XuGap.MagneticGrid.Regularity.Estimate.profile_bound

end XuGap.MagneticGrid.Regularity
