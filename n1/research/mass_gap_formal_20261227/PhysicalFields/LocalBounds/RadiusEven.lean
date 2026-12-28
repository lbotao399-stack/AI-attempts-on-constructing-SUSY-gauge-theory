import LocalBounds.RadiusCut
import LocalBounds.RadiusOdd

/-!
Fixed-radius even reindexing. The same inverse operator at u/r has
denominator r d and numerator u s in the new units. The two inner
charges and both odd columns acquire the same factor sqrt r.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose Spectral

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4600

local notation "lo" => 𝓝[>] (0:ℝ)

variable {r u j L : ℝ}
variable {G : Type} [Group G] [MeasurableSpace G] [TopologicalSpace G]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {out : ℝ → H}


theorem Compose.radius_denominator (r u s d : ℝ) (z : ℂ) :
    (((u/r)*s : ℝ) : ℂ) * (z * (d:ℂ)⁻¹) =
    ((u*s : ℝ) : ℂ) * (z * ((r*d:ℝ):ℂ)⁻¹) := by
  simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_inv,mul_inv_rev,div_eq_mul_inv]
  ring

def Compose.radiusEven (hr : 1 ≤ r) (c : ℂ) (D : Timelike.EvenPatch G H j out) :
    Timelike.EvenPatch G H j (fun u => c • out (u/r)) :=
  let h := zero_lt_one.trans_le hr
  let a := c * (Real.sqrt r : ℂ)
  { core := D.core
    S := radiusAlgebra h D.S
    P := fun u => D.P (u/r)
    cut := radius_cut h D.cut
    Ω := D.Ω
    ground := by
      change ((r:ℂ) • D.S.P 0) D.Ω = 0
      rw [LinearMap.smul_apply,D.ground,smul_zero]
    fixed := fun u hu => D.fixed _ (div_pos hu h)
    T := c • D.T
    comm := by
      intro u hu
      rw [(radius_charges h D.S D.cut hu.le 0).1,(radius_charges h D.S D.cut hu.le 0).2]
      obtain ⟨hx,hy⟩ := D.comm _ (div_pos hu h)
      exact ⟨(hx.smul_left _).smul_right _, (hy.smul_left _).smul_right _⟩
    s := D.s
    pos := D.pos
    d := r • D.d
    χ := fun u => D.χ (u/r)
    B := fun u => D.B (u/r)
    support := by
      filter_upwards [(radius_limit h).eventually D.support] with u hu
      intro k hk
      exact mul_ne_zero h.ne' (hu _ hk)
    read := by
      filter_upwards [(radius_limit h).eventually D.read] with u hu
      rw [hu]
      rfl
    translate := by
      filter_upwards [(radius_limit h).eventually D.translate] with u hu
      intro hp f
      change (bispinor (fun i => (r:ℂ) • D.S.P i) 0 0
        (D.cut.core (div_pos hp h).le (D.B (u/r) f.f D.Ω)) : H) = _
      rw [radius_bispinor,LinearMap.smul_apply,Submodule.coe_smul_of_tower,hu (div_pos hp h)]
      have eq : (fun k => f.f k * (((r • D.d) k : ℝ) : ℂ)) =
          (r:ℂ) • (fun k => f.f k * (D.d k : ℂ)) := by
        funext k
        simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,Complex.ofReal_mul,Pi.smul_apply]
        ring
      rw [eq,map_smul,ContinuousLinearMap.smul_apply]
    A := fun u => D.A (u/r)
    inverse := by
      filter_upwards [(radius_limit h).eventually D.inverse] with u hu
      rw [hu]
      exact congrArg (D.B (u/r)) (funext fun k => radius_denominator r u D.s (D.d k) _)
    X := fun u => a • D.X (u/r)
    Y := fun u => a • D.Y (u/r)
    inner := by
      filter_upwards [(radius_limit h).eventually D.inner] with u hu
      intro hp
      obtain ⟨hx,hy⟩ := hu (div_pos hp h)
      rw [(radius_charges h D.S D.cut hp.le 0).1,(radius_charges h D.S D.cut hp.le 0).2]
      simp only [a,hx,hy,mul_smul,ContinuousLinearMap.smul_apply,map_smul,← smul_sub]
      exact ⟨smul_comm _ _ _,smul_comm _ _ _⟩
    oddQ := odd_radius hr a D.oddQ
    oddBar := odd_radius hr a D.oddBar }

theorem Compose.even_radius (hr : 1 ≤ r) (c : ℂ) (h : Timelike.EvenRead G j out) :
    Timelike.EvenRead G j (fun u => c • out (u/r)) := by
  obtain ⟨n,x,hx,eq⟩ := h
  refine ⟨n,fun i u => c • x i (u/r),fun i => (hx i).map (radiusEven hr c),?_⟩
  filter_upwards [(radius_limit (zero_lt_one.trans_le hr)).eventually eq] with u hu
  rw [hu,Finset.smul_sum]

#print axioms XuGap.Compose.radius_denominator
#print axioms XuGap.Compose.even_radius
end XuGap
