import SeriesCaps

/-!
# Exact control of the marked coefficient in the limit of the interaction series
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

def fullBudget (d : Band U B) (D : ℝ) (s : Selection) (L : List Stencil) (e : ℝ) :=
  18*(stencilPrice L*shiftPrice D B*(n:ℝ)⁻¹)+remainderBudget d D s L*e

theorem four_allowed (d : Band U B) (hu : u ∈ missing d.F) (hv : v ∈ missing d.F)
    (hw : w ∈ missing d.F) (ht : t ∈ missing d.F)
    (nu : ‖u‖ = 1) (nv : ‖v‖ = 1) (nw : ‖w‖ = 1) (nt : ‖t‖ = 1) :
    allowed d [u,v,w,t] := by
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact ⟨hu,nu⟩
  · exact ⟨hv,nv⟩
  · exact ⟨hw,nw⟩
  · exact ⟨ht,nt⟩

theorem ordered_estimate {x y v r : ℂ} {a b : ℝ} (p : r = (‖r‖:ℂ))
    (g : ‖x-y‖ ≤ a) (h : ‖v‖ ≤ r.re*b) :
    ‖r*x+v-r*y‖ ≤ r.re*(a+b) := by
  have hr : r.re = ‖r‖ := by simpa using congrArg Complex.re p
  rw [add_sub_right_comm,←mul_sub,mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ h)
  rw [norm_mul,hr]
  exact mul_le_mul_of_nonneg_left g (norm_nonneg r)

theorem uniform_marked (p : 0 ≤ D) (h : loops (seam U) (D*(n:ℝ)⁻¹^2))
    (g₀ : ready s B n K) (q : U ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4))
    (o : Ordered Z) (k : normalizedTest L)
    (pf : unitTest f) (pg : unitTest g) (c : NormalTerms d D s L f g z e)
    (small : e ≤ 1/2) (short : stencilPrice L*shiftPrice D B*(n:ℝ)⁻¹ ≤ 1)
    (hu : u ∈ missing d.F) (hv : v ∈ missing d.F)
    (hw : w ∈ missing d.F) (ht : t ∈ missing d.F)
    (nu : ‖u‖ = 1) (nv : ‖v‖ = 1) (nw : ‖w‖ = 1) (nt : ‖t‖ = 1) (j : ℕ) :
    ‖wordRead Z [u,v,w,t] (z.source j) - Z.D.det*creationPair f g u v w t‖ ≤
      Z.D.det.re*fullBudget d D s L e := by
  obtain ⟨T⟩ := band_slope g₀ d q
  rw [short_four o T hu hv hw ht _ _ c.first c.second]
  exact ordered_estimate (reading_sign Z o)
    (stencil_polar (size_eight g₀) p h d k pf pg short hu hv hw ht nu nv nw nt)
    (remainder_control p h g₀ q o (four_allowed d hu hv hw ht nu nv nw nt) rfl pf pg c small j)

theorem limit_marked (p : 0 ≤ D) (h : loops (seam U) (D*(n:ℝ)⁻¹^2))
    (g₀ : ready s B n K) (q : U ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4))
    (o : Ordered Z) (k : normalizedTest L)
    (pf : unitTest f) (pg : unitTest g) (c : NormalTerms d D s L f g z e)
    (small : e ≤ 1/2) (short : stencilPrice L*shiftPrice D B*(n:ℝ)⁻¹ ≤ 1)
    (hu : u ∈ missing d.F) (hv : v ∈ missing d.F)
    (hw : w ∈ missing d.F) (ht : t ∈ missing d.F)
    (nu : ‖u‖ = 1) (nv : ‖v‖ = 1) (nw : ‖w‖ = 1) (nt : ‖t‖ = 1) :
    ∃ r : ℂ, Tendsto (fun j => wordRead Z [u,v,w,t] (z.source j)) atTop (𝓝 r) ∧
      ‖r - Z.D.det*creationPair f g u v w t‖ ≤ Z.D.det.re*fullBudget d D s L e := by
  obtain ⟨r,a⟩ := series_exists p h g₀ q o (four_allowed d hu hv hw ht nu nv nw nt) rfl
    (c.unmarked.trans small)
  refine ⟨r,a,le_of_tendsto (a.sub_const _).norm (Eventually.of_forall ?_)⟩
  exact uniform_marked p h g₀ q o k pf pg c small short hu hv hw ht nu nv nw nt

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.four_allowed
#print axioms XuGap.MagneticGrid.ordered_estimate
#print axioms XuGap.MagneticGrid.uniform_marked
#print axioms XuGap.MagneticGrid.limit_marked
