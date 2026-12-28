import MeshSupport

/-!
# Positive lower and upper samples on a ball attaining the two extrema
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open Filter Topology MeasureTheory Real
open scoped ContDiff
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {ρ : ℝ} {K : ℕ} {x y : MagCoord}
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure)
variable {S : MagneticScales} {b : Micro S}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance

set_option synthInstance.maxHeartbeats 200000
open scoped Classical
variable [NeZero n] {m : ℕ} {s t r : ℝ}
open Metric
variable {f g : MagCoord → ℝ}

structure Sampler (f : MagCoord → ℝ) where
  point : Bool → ℕ → MagCoord → MagCoord
  within : ∀ b (n : ℕ) x, point b n x ∈ closedBall x (n:ℝ)⁻¹
  low : ∀ (n : ℕ) x, IsMinOn f (closedBall x (n:ℝ)⁻¹) (point false n x)
  high : ∀ (n : ℕ) x, IsMaxOn f (closedBall x (n:ℝ)⁻¹) (point true n x)

theorem sampler_exists (h : Continuous f) : Nonempty (Sampler f) := by
  have ne (n : ℕ) (x : MagCoord) : (closedBall x (n:ℝ)⁻¹).Nonempty :=
    ⟨x,mem_closedBall_self (by positivity)⟩
  choose p hp ep using fun n x =>
    (isCompact_closedBall _ _).exists_isMinOn (ne n x) h.continuousOn
  choose q hq eq using fun n x =>
    (isCompact_closedBall _ _).exists_isMaxOn (ne n x) h.continuousOn
  exact ⟨⟨fun b => if b then q else p,by intro b; cases b; exact hp; exact hq,ep,eq⟩⟩

def Sampler.coeff (p : Sampler f) (b : Bool) (u : FlatSite n) :=
  f (p.point b n (meshPoint u))

def interpolate (a : FlatSite n → ℝ) (y : MagCoord) :=
  ∑ u : FlatSite n, a u * meshCell n (meshPoint u) y

def Sampler.read (p : Sampler f) (b : Bool) (n : ℕ) [NeZero n] :=
  interpolate (n:=n) (p.coeff b)

theorem interpolate_regular (h : 2 < n) (a : FlatSite n → ℝ) :
    ContDiff ℝ ∞ (interpolate a) := ContDiff.sum fun _ _ => contDiff_const.mul (mesh_regular h _)

theorem interpolate_nonneg (h : 2 < n) {a : FlatSite n → ℝ} (e : ∀ u, 0 ≤ a u) (y : MagCoord) :
    0 ≤ interpolate a y := sum_nonneg fun u _ => mul_nonneg (e u) (mesh_nonneg h _ _)

theorem interpolate_mass (h : 2 < n) (S : MagneticScales) (a : FlatSite n → ℝ) :
    profileMass S (interpolate a) = ∑ u, a u * cellVolume S n := by
  unfold profileMass interpolate
  have b (u : FlatSite n) (_ : u ∈ univ) :
      IntegrableOn (fun y => a u * meshCell n (meshPoint u) y) (Set.Icc (0:MagCoord) 1) :=
    (continuous_const.mul (mesh_regular h _).continuous).continuousOn.integrableOn_compact isCompact_Icc
  rw [integral_finset_sum _ b,mul_sum]
  apply sum_congr rfl
  intro u _
  rw [integral_const_mul,mul_left_comm,←mesh_mass h S (meshPoint u)]
  rfl

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.sampler_exists
#print axioms XuGap.MagneticGrid.interpolate_regular
#print axioms XuGap.MagneticGrid.interpolate_nonneg
#print axioms XuGap.MagneticGrid.interpolate_mass
