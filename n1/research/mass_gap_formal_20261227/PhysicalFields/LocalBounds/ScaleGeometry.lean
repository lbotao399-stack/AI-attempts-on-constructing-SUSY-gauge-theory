import LocalBounds.SiteDiamond

/-!
# A normalized distance and a strict physical diamond

At separation r*z, r ≥ 1 and 1 ≤ z ≤ 2, the original position has
radius at most r. The open diamond of radius 2r works for every
member of the original shrinking sequence.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose
open Continuum
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 4500

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {S Λ : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : PointFamily m Λ} {w : Momentum} {r : ℝ}
    {n : ℕ} {M : ℝ} {W : ℕ → Ops D}
local notation "OpH" => H →L[ℂ] H

variable (g : Generators m) (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)

variable {O O' : Set Spacetime} {p p' : Bool} {A B : Ops D}

variable {b : ContDiffBump (0:ℝ)} {a c : Λ} {x y : Spacetime} {R : ℝ}
    {L : Spatial →L[ℝ] Spacetime}

theorem Compose.dyadic_length (hr : 1 ≤ r) :
    ∃ k : ℕ, ∃ z ∈ Ico (1:ℝ) 2, r = 2^k*z := by
  obtain ⟨k,hk,hu⟩ := exists_nat_pow_near hr (by norm_num : (1:ℝ) < 2)
  have hp : 0 < (2:ℝ)^k := by positivity
  refine ⟨k,r/2^k,⟨(one_le_div hp).mpr hk,(div_lt_iff₀ hp).mpr ?_⟩,?_⟩
  · simpa only [pow_succ'] using hu
  · rw [mul_div_cancel₀ _ hp.ne']

theorem Compose.site_radius (hw : w 0 = 0) (hu : ‖w‖ = 1)
    {z : ℝ} (hz : z ∈ Icc (1:ℝ) 2) (hr : 1 ≤ r) (i : Bool) :
    |sitePosition w (r*z) i 0| + ‖space (sitePosition w (r*z) i)‖ ≤ r := by
  have hs : ‖space (coordinates w)‖ = 1 := by
    rw [← hu,EuclideanSpace.norm_eq,EuclideanSpace.norm_eq,Fin.sum_univ_succ (n:=3),hw,
      norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add]
    rfl
  have hx : (coordinates w) 0 = 0 := hw
  have hp := zero_lt_one.trans_le hr
  have hp' := zero_lt_one.trans_le hz.1
  have h : 0 ≤ r*z/2 := by positivity
  cases i <;> simp [sitePosition,map_neg,map_smul,hx,norm_smul,hs,Real.norm_of_nonneg h] <;>
    linarith [mul_le_mul_of_nonneg_left hz.2 hp.le]

theorem Compose.scale_inside (F : PointFamily m Λ) (a b : Λ) (hw : w 0 = 0) (hu : ‖w‖ = 1)
    {z : ℝ} (hz : z ∈ Icc (1:ℝ) 2) (hr : 1 ≤ r) (j : ℕ) :
    LinePoly F g pos (diamond 0 (r*2)) (xor (F.parity a) (F.parity b))
      (orderedWord g pos F a b w (r*z) j) := by
  have h (i : Bool) :
      |sitePosition w (r*z) i 0| + ‖space (sitePosition w (r*z) i)‖ ≤ r*2-1 :=
    (site_radius hw hu hz hr i).trans (by linarith)
  rw [show r*2 = r*2-1+1 by ring]
  exact .prod (.read a _ _ (site_inside _ (h false) j))
    (.read b _ _ (site_inside _ (h true) j))

#print axioms XuGap.Compose.dyadic_length
#print axioms XuGap.Compose.site_radius
#print axioms XuGap.Compose.scale_inside
end XuGap
