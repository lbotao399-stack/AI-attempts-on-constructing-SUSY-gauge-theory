import ChargeLimit.GLMassError

/-! Uniform bounds for the cap, the radial error and the genuinely mixed remainder. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}
open Annulus (radial coord region)
variable {C D : ℝ} {P Q : Base → ℝ} {p : Base} {x y : Space}

def gap (P : Base → ℝ) (r h : ℝ) (u : Space) := P (r,h,u) - P (0,h,u)

lemma joint_error (hP : Regular P) (he : EvenMass P)
    (hn : 0 ≤ C) (hb : ∀ p ∈ chart, |dh (dh (dr P)) p| ≤ C)
    (hp : (r,h,u) ∈ chart) (hu : ‖u‖ = 1) :
    |gap P r h u - gap P r 0 u| ≤ C*h^2*r := by
  have hd (t : ℝ) (ht : t ∈ Icc 0 r) :
      HasDerivAt (fun s => P (s,h,u) - P (s,0,u))
        (dr P (t,h,u) - dr P (t,0,u)) t :=
    (radial_deriv hP (chart_safe (chart_radial hp ht))).fun_sub
      (radial_deriv hP (chart_safe (chart_mass (chart_radial hp ht) hu ⟨le_rfl,zero_le_one⟩)))
  rw [gap,gap,sub_sub_sub_comm]
  exact slope_bound hp.1.1 hd fun t ht =>
    mass_error hP.dr (even_radial hP he) hn hb (chart_radial hp ht) hu

structure Estimates (P : Base → ℝ) (C : ℝ) : Prop where
  reg : Regular P
  one : 1 ≤ C
  uniform : ∀ p ∈ chart, |P p| ≤ C
  radial : ∀ {r h u}, (r,h,u) ∈ chart → |gap P r h u| ≤ C*r
  mass : ∀ {r h u}, (r,h,u) ∈ chart → ‖u‖ = 1 → |P (r,h,u) - P (r,0,u)| ≤ C*h^2
  mixed : ∀ {r h u}, (r,h,u) ∈ chart → ‖u‖ = 1 →
    |gap P r h u - gap P r 0 u| ≤ C*h^2*r

lemma Estimates.pos (hp : Estimates P C) : 0 < C := zero_lt_one.trans_le hp.one

theorem estimates (i j : Fin 4) : ∃ C : ℝ, Estimates (profile i j) C := by
  have hP := regular i j
  have he := even_mass i j
  obtain ⟨a,ha⟩ := hP.bound
  obtain ⟨b,hb⟩ := hP.dr.bound
  obtain ⟨c,hc⟩ := hP.dh.dh.bound
  obtain ⟨d,hd⟩ := hP.dr.dh.dh.bound
  let C := max 1 (max (max a b) (max c d))
  have h₀ : 1 ≤ C := le_max_left ..
  have h₁ : max a b ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : max c d ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hn := zero_le_one.trans h₀
  refine ⟨C,hP,h₀,fun p hp => (ha p hp).trans ((le_max_left _ _).trans h₁),?_,?_,?_⟩
  · intro r h u hp
    exact slope_bound (f:=fun t => profile i j (t,h,u))
      (g:=fun t => dr (profile i j) (t,h,u)) hp.1.1
      (fun t ht => radial_deriv hP (chart_safe (chart_radial hp ht)))
      (fun t ht => (hb _ (chart_radial hp ht)).trans ((le_max_right _ _).trans h₁))
  · exact fun hp => mass_error hP he hn
      (fun p h => (hc p h).trans ((le_max_left _ _).trans h₂)) hp
  exact fun hp => joint_error hP he hn
    (fun p h => (hd p h).trans ((le_max_right _ _).trans h₂)) hp

end ChargeLimit.VectorLoop
