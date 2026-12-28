import EdgeSites

/-! # Uniform spacelike exchange for time smears with vacuum constants restored -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}
    {R : ℝ → ℝ → H →L[ℂ] H} {Q : ℝ → Set (H →L[ℂ] H)}
    {C A p c δ B N : ℝ} {m b n : ℕ}


set_option maxHeartbeats 400000
open Metric Compose
open Continuum (Ops Sector Motion Generators Charges PointFamily)
variable {J : JointSpectrum H} {s : Sector J.resolution.smooth}
    {d e r : ℝ} {z w : ℂ} {X Y : Ops J.resolution.smooth}
    {G : Module.End ℂ J.resolution.smooth}
local notation "Oph" => H →L[ℂ] H

open Continuum (Point basis hookTests space)
variable {m₀ : Motion s} {α : Type} {p : Filter α} {Λ : Type*} {P₀ : PointFamily m₀ Λ}
    (g₀ : Generators m₀) (pos : ∀ u : J.resolution.smooth, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)
    {x y : Spacetime} {a b : Λ}

theorem edge_inside (hr : 0 < r) :
    ∀ᶠ j in atTop, ∀ x : Spacetime, ∀ t : ℝ, |t| ≤ 2*r →
      ∀ u : ℝ, siteTest j u ≠ 0 → x + t • basis 0 + u • basis 0 ∈ diamond x (4*r) := by
  have h := heat_inside (x := 0) (ρ := 0) (r := 2*r) (R := 4*r) (by simp) (by linarith)
  filter_upwards [h] with j hj
  intro x t ht u hu
  have hv := hj t ht u hu
  rw [zero_add] at hv
  rw [add_assoc]
  generalize t • basis 0 + u • basis 0 = w at hv ⊢
  simpa [diamond] using hv

theorem edge_translate_scalar (m₀ : Motion s) (x : Spacetime) (X : Ops J.resolution.smooth)
    (v : ℂ) : translateOp m₀ x (X + v • 1) = translateOp m₀ x X + v • 1 := by
  let R := (coreIso (translation_bands m₀ x)).symm
  apply Subtype.ext
  apply LinearMap.ext
  intro u
  change R.symm (X.act (R u) + v • R u) = R.symm (X.act (R u)) + v • u
  rw [map_add,map_smul,R.symm_apply_apply]

theorem edge_local (loc : P₀.Local g₀ pos hookTests)
    (hp : gradePhase (P₀.parity a) (P₀.parity b) = 1)
    (v w : ℂ) (hr : 0 < r) {u u' : α → Spacetime} {j : α → ℕ}
    (sep : ∀ᶠ i in p, 8*r + |u i 0 - u' i 0| < ‖space (u i) - space (u' i)‖)
    (hj : Tendsto j p atTop) :
    ∀ᶠ i in p, edgeCommutes m₀ (2*r)
      (edgeSite g₀ pos (P₀.point a) v (u i) (j i))
      (edgeSite g₀ pos (P₀.point b) w (u' i) (j i)) := by
  filter_upwards [sep,hj.eventually (edge_inside hr)] with i hi h
  intro t ht
  have hL : LinePoly P₀ g₀ pos (diamond (u i) (4*r)) (P₀.parity a)
      (siteRead g₀ pos (P₀.point a) (j i) (u i + t • basis 0)) :=
    LinePoly.read a _ _ (h (u i) t ht.le)
  have hR : LinePoly P₀ g₀ pos (diamond (u' i) (4*r)) (P₀.parity b)
      (siteRead g₀ pos (P₀.point b) (j i) (u' i)) := by
    apply LinePoly.read
    simpa only [zero_smul,add_zero] using h (u' i) 0 (by rw [abs_zero]; positivity)
  have hc := poly_local g₀ pos loc (diamond_open _ _) (diamond_open _ _)
    (diamonds_spacelike (by linarith)) hL hR
  rw [hp,one_smul] at hc
  rw [edgeSite,edgeSite,edge_translate_scalar,heat_site_translate]
  simp only [add_mul,mul_add,mul_smul_comm,smul_mul_assoc,one_mul,mul_one,hc,smul_add,smul_smul]
  rw [mul_comm v w]
  abel

theorem edge_separation {u u' : α → Spacetime} (hu : Tendsto u p (𝓝 x))
    (hv : Tendsto u' p (𝓝 y)) (h : 8*r + |x 0-y 0| < ‖space x-space y‖) :
    ∀ᶠ i in p, 8*r + |u i 0-u' i 0| < ‖space (u i)-space (u' i)‖ :=
  (tendsto_const_nhds.add (((tendsto_pi_nhds.mp hu 0).sub
    (tendsto_pi_nhds.mp hv 0)).abs)).eventually_lt
    (((space.continuous.tendsto _).comp hu).sub ((space.continuous.tendsto _).comp hv)).norm h

#print axioms XuGap.EnergyUnits.edge_inside
#print axioms XuGap.EnergyUnits.edge_translate_scalar
#print axioms XuGap.EnergyUnits.edge_local
#print axioms XuGap.EnergyUnits.edge_separation

end EnergyUnits
end XuGap
