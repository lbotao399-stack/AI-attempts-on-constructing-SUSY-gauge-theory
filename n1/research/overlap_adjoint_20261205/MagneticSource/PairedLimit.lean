import SeriesError

/-!
# Paired orientation and the full marked limit without a vacuum quotient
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
variable [NeZero n] {U : Config n} {B D : ℝ} {s : Selection} {K : ℕ}
variable {d : Band U B} {T : BandSlope d}
open Matrix
variable {m : ℕ} {Z : Reading d m}

open Filter Topology
variable {u v w t : Fields n} {e b : ℝ} {z : Increments n}
variable {l : List (Fields n)} {f g : Site n → ℝ} {L : List Stencil}

def fourColumns (u v : Fields n) :=
  [u,gridJ physicalJ u,v,gridJ physicalJ v]

theorem graph_partner (d : Band U B) (hu : u ∈ missing d.F) :
    gridJ physicalJ u ∈ missing d.F :=
  zero_pair _ (band_graph d).1
    (graph_reality _ _ (band_graph d).1 (band_graph d).2.1 d.transport) _ hu

theorem signed_error {x r a : ℂ} {e : ℝ} (c : r = (‖r‖:ℂ)) (p : 0 ≤ e)
    (q : ‖x-r*a‖ ≤ r.re*e) :
    ∃ y : ℂ, ‖y‖ ≤ e ∧ x = r*(a+y) := by
  by_cases h : r = 0
  · subst r
    simp only [zero_mul,sub_zero,Complex.zero_re] at q
    have t := norm_eq_zero.mp (q.antisymm (norm_nonneg _))
    exact ⟨0,by rwa [norm_zero],by rw [t,zero_mul]⟩
  refine ⟨(x-r*a)/r,?_,?_⟩
  · rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr h),mul_comm e]
    have z : r.re = ‖r‖ := by simpa using congrArg Complex.re c
    rwa [z] at q
  · field_simp
    ring

theorem paired_limit (p : 0 ≤ D) (h : loops (seam U) (D*(n:ℝ)⁻¹^2))
    (g₀ : ready s B n K) (q : U ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4))
    (o : Ordered Z) (k : normalizedTest L)
    (pf : unitTest f) (pg : unitTest g) (c : NormalTerms d D s L f g z e)
    (small : e ≤ 1/2) (short : stencilPrice L*shiftPrice D B*(n:ℝ)⁻¹ ≤ 1)
    (good : fullBudget d D s L e ≤ 1/64)
    (hu : u ∈ missing d.F) (hv : v ∈ missing d.F)
    (nu : ‖u‖ = 1) (nv : ‖v‖ = 1) :
    ∃ y : ℂ, ‖y‖ ≤ 1/64 ∧
    Tendsto (fun j => wordRead Z (fourColumns u v) (z.source j)) atTop
      (𝓝 (Z.D.det * (slotPair f g (asSite u) (asSite (gridJ physicalJ u))
            (asSite v) (asSite (gridJ physicalJ v)) + y))) := by
  obtain ⟨r,t,a⟩ := limit_marked p h g₀ q o k pf pg c small short
    hu (graph_partner d hu) hv (graph_partner d hv) nu
    ((fieldJ_norm u).trans nu) nv ((fieldJ_norm v).trans nv)
  rw [creation_exact f g hu.2 hv.2] at a
  obtain ⟨y,b,w⟩ := signed_error (reading_sign Z o) (by norm_num : (0:ℝ) ≤ 1/64)
    (a.trans (mul_le_mul_of_nonneg_left good (determinant_nonnegative o)))
  exact ⟨y,b,w ▸ t⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.graph_partner
#print axioms XuGap.MagneticGrid.signed_error
#print axioms XuGap.MagneticGrid.paired_limit
