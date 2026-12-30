import LoRawClaim
import LoVertical

/-!
# Moving the base point of an analytic word a short distance
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory LorentzGerm LorentzRaw
namespace LorentzScalar
variable {T : Theory} {W : Type} {P : Words T W} {w : W}

theorem open_orbit (m : Motions P) (h : Small P w) :
    ∀ᶠ s : ℝ in 𝓝 0, Small P (P.turn s w) := by
  obtain ⟨_,r,p,V,d,e⟩ := h
  have u (y : ℝ) (j : |y| < r) : V (it y) = T.U.lor (boost y) (P.val w) := (e _ j).2.2
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (half_pos p)] with s i
  have hs : |s| < r/2 := by simpa [Metric.mem_ball,Real.dist_eq] using i
  have z : ‖(s:ℂ)‖ < r/2 := by simpa using hs
  have fit : MapsTo (fun z : ℂ => z+s) (Metric.ball 0 (r/2)) (Metric.ball 0 r) := by
    intro x hx
    rw [Metric.mem_ball,dist_zero_right] at hx ⊢
    exact within hx z
  obtain ⟨a,b,_⟩ := e s (by linarith)
  refine ⟨a,r/2,half_pos p,fun z => V (z+s),
    d.comp (differentiableOn_id.add (differentiableOn_const _)) fit,?_⟩
  intro t ht
  have k : |t+s| < r := (abs_add_le t s).trans_lt (by linarith)
  obtain ⟨j,l,_⟩ := e _ k
  dsimp only
  rw [m.turn_add,← Complex.ofReal_add,l,← b]
  exact ⟨j,rfl,vertical p d u t ht z⟩

#print axioms LorentzScalar.open_orbit
end LorentzScalar
