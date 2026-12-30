import CompareSwitch

/-!
# Integral lifts of actual four-box paths through the magnetic seams
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {x y f g u v w : Fields n}

open XuGap.MagneticMixedDerivatives947 (MagCoord)
open XuGap.ActualFiniteSU2OverlapU01 (coord)
open XuGap.ActualMagneticSignedPaths (Step stepVector)
open XuGap.ActualMagneticPathTransport (displacement)
open XuGap.ActualNativeHaarWeights (Index)

def reaches (d : ℝ) (x : Site n) (y : Site m) : Prop :=
  ∃ z : Index, dist (shiftedPoint (unitSite y) z) (unitSite x) ≤ d

theorem reaches.self (x : Site n) : reaches 0 x x := by
  refine ⟨0,?_⟩
  rw [show shiftedPoint (unitSite x) 0 = unitSite x by ext i; simp [shiftedPoint], dist_self]

theorem reaches.mono {d r : ℝ} {x : Site n} {y : Site m} (h : reaches d x y)
    (a : d ≤ r) : reaches r x y :=
  h.imp fun _ e => e.trans a

theorem reaches.trans {a b : ℝ} {x : Site n} {y : Site m} {w : Site k}
    (p : reaches a x y) (q : reaches b y w) : reaches (a+b) x w := by
  obtain ⟨s,u⟩ := p
  obtain ⟨t,v⟩ := q
  refine ⟨t+s,?_⟩
  have l : dist (shiftedPoint (unitSite w) (t+s)) (shiftedPoint (unitSite y) s) ≤ b := by
    have a₀ := dist_nonneg.trans v
    rw [dist_pi_le_iff a₀] at v ⊢
    intro i
    rw [Real.dist_eq,shiftedPoint,shiftedPoint,Pi.add_apply,Int.cast_add,
      show unitSite w i + ((t i:ℝ)+s i) - (unitSite y i + (s i:ℝ)) =
        unitSite w i + (t i:ℝ) - unitSite y i by ring,←Real.dist_eq]
    exact v i
  rw [add_comm a b]
  exact (dist_triangle _ (shiftedPoint (unitSite y) s) _).trans (add_le_add l u)

theorem unit_entry_coord (x : Site n) (i : Fin 4) :
    unitSite x i = ((coord x i).val:ℝ)/n := by fin_cases i <;> rfl

theorem unit_in_cube (x : Site n) : unitSite x ∈ Set.Icc (0:MagCoord) 1 := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (coord x 0).isLt)
  constructor
  · intro i
    rw [unit_entry_coord]
    change (0:ℝ) ≤ _
    positivity
  · intro i
    rw [unit_entry_coord]
    exact (div_le_one hn).mpr (Nat.cast_le.mpr (coord x i).isLt.le)

theorem lift_add [NeZero n] (x y : Fin n) (z : ℤ) (h : y = x + (z : Fin n)) :
    ∃ k : ℤ, (y.val:ℝ)/n + (k:ℝ) - (x.val:ℝ)/n = (z:ℝ)/n := by
  have e : (n : ℤ) ∣ ((x.val:ℤ)+z-y.val : ℤ) := by
    rw [←CharP.intCast_eq_zero_iff (Fin n) n]
    simp [h]
  obtain ⟨k,e⟩ := e
  have f : (x.val:ℝ)+z-y.val = (n:ℝ)*k := by exact_mod_cast e
  refine ⟨k,?_⟩
  have a : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp
  linarith only [f]

theorem lifted_end [NeZero n] [NeZero m] (x : Site n) (p : List Step)
    (i : Fin 4) :
    ∃ z : ℤ, unitSite (endSite p (baseSite m x)) i + (z:ℝ) - unitSite x i =
      (displacement stepVector p i:ℝ)/((n:ℝ)*m) := by
  obtain ⟨z,e⟩ := lift_add _ _ _ (end_entry (baseSite m x) p i)
  rw [base_coord,Nat.cast_mul,Nat.cast_mul] at e
  have hm := Nat.cast_ne_zero (R:=ℝ) |>.mpr (NeZero.ne m)
  have a : ((m:ℝ)*(coord x i).val)/((n:ℝ)*m) = ((coord x i).val:ℝ)/n := by
    rw [mul_comm (n:ℝ) (m:ℝ),mul_div_mul_left _ _ hm]
  rw [a] at e
  exact ⟨z,by rw [unit_entry_coord,unit_entry_coord,Nat.cast_mul]; exact e⟩

theorem box_limit (a : Odd m) (x : Site m) (i : Fin 4) :
    -(↑(m/2:ℕ):ℤ) ≤ centeredBox x i ∧ centeredBox x i ≤ (↑(m/2:ℕ):ℤ) := by
  have h := (coord x i).isLt
  obtain ⟨k,e⟩ := a
  unfold centeredBox offsets
  omega

theorem four_radius [NeZero n] [NeZero m] (a : Odd m) (x : Site n) (q : Placement m)
    (r : Site m) : reaches (2*((n:ℝ)⁻¹-((n*m:ℕ):ℝ)⁻¹)) x (placed n m q (x,r)) := by
  rw [←placed_end]
  choose z hz using lifted_end (m:=m) x (route q r)
  have hm : 1 ≤ (m:ℝ) := Nat.one_le_cast.mpr (NeZero.pos m)
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have h : 2*((n:ℝ)⁻¹-((n*m:ℕ):ℝ)⁻¹) = 2*((m:ℝ)-1)/((n:ℝ)*m) := by
    rw [Nat.cast_mul]
    field_simp
  rw [h]
  refine ⟨z,(dist_pi_le_iff (by have := sub_nonneg.mpr hm; positivity)).mpr fun i => ?_⟩
  rw [Real.dist_eq,shiftedPoint,hz,abs_div,abs_of_pos (show 0 < (n:ℝ)*m by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have l : |displacement stepVector (route q r) i| ≤ 2*((m:ℤ)-1) := by
    rw [four_boxes,abs_le]
    simp only [Pi.add_apply]
    have u := box_limit a q.1 i
    have v := box_limit a q.2.1 i
    have w := box_limit a q.2.2.1 i
    have t := box_limit a r i
    obtain ⟨l,e⟩ := a
    omega
  exact_mod_cast l

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.reaches.self
#print axioms XuGap.MagneticGrid.Centered.reaches.mono
#print axioms XuGap.MagneticGrid.Centered.reaches.trans
#print axioms XuGap.MagneticGrid.Centered.unit_entry_coord
#print axioms XuGap.MagneticGrid.Centered.unit_in_cube
#print axioms XuGap.MagneticGrid.Centered.lift_add
#print axioms XuGap.MagneticGrid.Centered.lifted_end
#print axioms XuGap.MagneticGrid.Centered.box_limit
#print axioms XuGap.MagneticGrid.Centered.four_radius

/-!
# Uniform interior support after the physical side has been fixed
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {x y f g u v w : Fields n}

open XuGap.MagneticMixedDerivatives947 (MagCoord)
open XuGap.ActualFiniteSU2OverlapU01 (coord)
open XuGap.ActualMagneticSignedPaths (Step stepVector)
open XuGap.ActualMagneticPathTransport (displacement)
open XuGap.ActualNativeHaarWeights (Index)
open Metric Filter Topology

def interiorSafe (m : ℕ) [NeZero m] (d : ℝ) :=
  ∀ i : FlatSite m, ∀ n k : ℕ, ∀ [NeZero n] [NeZero k], ∀ x : Site n, ∀ y : Site k,
    inside m ≤ sampleProfile i n x → reaches d x y → inside m / 2 ≤ sampleProfile i k y

theorem interiorSafe.mono [NeZero m] {r d : ℝ} (h : interiorSafe m d) (s : r ≤ d) :
    interiorSafe m r := fun i n k _ _ x y a e => h i n k x y a (e.mono s)

theorem mesh_buffer [NeZero m] (a : 2 < m) :
    ∀ᶠ d : ℝ in 𝓝 0, interiorSafe m d := by
  unfold interiorSafe
  apply eventually_all.mpr
  intro i
  let T := cthickening 1 (Set.Icc (0:MagCoord) 1)
  have q : IsCompact T := isCompact_Icc.cthickening
  have c := (mesh_regular a (meshPoint i)).continuous
  obtain ⟨δ,hδ,u⟩ := Metric.uniformContinuousOn_iff.mp
    (q.uniformContinuousOn_of_continuous c.continuousOn) _ (half_pos (inside_pos m))
  filter_upwards [gt_mem_nhds hδ,ge_mem_nhds (zero_lt_one : (0:ℝ) < 1)] with d e t
  intro n k _ _ x y h g
  obtain ⟨z,l⟩ := g
  have p : unitSite x ∈ T := mem_cthickening_of_dist_le _ _ 1 _ (unit_in_cube x) (by simp)
  have b := mem_cthickening_of_dist_le _ _ 1 _ (unit_in_cube x) (l.trans t)
  have w := u _ b _ p (l.trans_lt e)
  rw [Real.dist_eq,mesh_periodic m _ _ z,abs_lt] at w
  unfold sampleProfile testAt at *
  linarith only [w.1,h]

theorem mesh_buffer_late [NeZero m] (a : 2 < m) (A : ℝ) :
    ∀ᶠ z : ℝ in atTop, ∀ n : ℕ, targetSide z ≤ n → interiorSafe m (A*(1+(blockRadius z:ℝ))/n) := by
  obtain ⟨δ,d,r⟩ := Metric.eventually_nhds_iff.mp (mesh_buffer a)
  filter_upwards [side_late (|A|/δ+1) 1] with x h
  intro n p
  apply r
  rw [Real.dist_eq,sub_zero,abs_div,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ 1 + blockRadius x by positivity),abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  rw [pow_one] at h
  rw [div_lt_iff₀ ((target_positive _).trans_le p),mul_comm δ _]
  apply (div_lt_iff₀ d).mp
  rw [mul_div_right_comm]
  linarith only [p,h,Nat.cast_nonneg (α:=ℝ) (blockRadius x)]

open MeasureTheory
open scoped ENNReal
variable {S : MagneticScales} {b : Micro S}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
variable [NeZero m] {a : 2 < m} {i j : FlatSite m} {C D : ℝ}

def supported (d : ℝ) (T : RootColor n → Fields k) :=
  ∀ j x, T j x ≠ 0 → reaches d j.1 x

theorem supported.remains {r : ℝ} {T : RootColor S.n → Fields b.side}
    (w : supported r T) (a : interiorSafe m r) (l : FlatSite m) :
    remains b l (inside m/2) T := by
  intro j h x q
  by_contra u
  exact not_lt_of_ge (a l S.n b.side _ _ h (w j x u)) q

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.interiorSafe.mono
#print axioms XuGap.MagneticGrid.Centered.mesh_buffer
#print axioms XuGap.MagneticGrid.Centered.mesh_buffer_late
#print axioms XuGap.MagneticGrid.Centered.supported.remains
