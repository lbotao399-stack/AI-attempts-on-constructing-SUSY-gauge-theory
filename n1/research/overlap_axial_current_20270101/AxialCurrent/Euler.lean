import LatticeDag.Split.Charges.Running

/-! For two labels with zero derivatives the normalized two-point reading has logarithmic derivative six. Only separated supports occur. -/

noncomputable section

open Filter Topology Set Function
open Complex Matrix GoT GoT.Theory LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.FieldNodes
open scoped SchwartzMap ComplexConjugate
open MeasureTheory LatticeDag.Action LatticeDag.Charges LatticeDag.WardLabels
open LatticeDag.Xi LatticeDag.Decay
namespace AxialCurrent

variable {T : Theory} {ω : Word T.L → ℂ}

theorem stationary_euler (L : Local T ω) {u v : T.L} (du : ∀ μ, T.der μ u = 0)
    {f g : Test} (s : SepA [f, g]) :
    ω [(u,eul f),(v,g)] = -4 * ω [(u,f),(v,g)] := by
  have d (ν) : ω [(u,partialT ν (xT ν f)),(v,g)] = 0 := by
    have sx : SepA (xT ν f :: tests [(v,g)]) := sep_sub (xT_support ν f) s
    have t := w_der L (V := u) ν sx
    rw [du, w_zero L sx] at t
    exact neg_eq_zero.mp t.symm
  have y := euler_sum L (u := u) (l := [(v,g)]) s
  simp only [d,Finset.sum_const_zero] at y
  linear_combination -y

theorem pair_euler (L : Local T ω) {u v : T.L} (du : ∀ μ, T.der μ u = 0)
    (dv : ∀ μ, T.der μ v = 0) (pu : T.par u = u)
    {f g : Test} (s : SepA [f, g]) :
    ω [(u,eul f),(v,g)] + ω [(u,f),(v,eul g)] = -8 * ω [(u,f),(v,g)] := by
  obtain ⟨cf,cg,d⟩ := sepA_two.mp s
  have se : SepA [f,eul g] := sepA_two.mpr
    ⟨cf,cg.of_isClosed_subset (isClosed_tsupport _) (eul_support g),d.mono_right (eul_support g)⟩
  have t : SepA [g,f] := sepA_two.mpr ⟨cg,cf,d.symm⟩
  rw [stationary_euler L du s,LatticeDag.Decay.swap L pu se,stationary_euler L dv t,
    LatticeDag.Decay.swap L pu s]
  ring

theorem stationary_slope {K : Ker T.L} (cl : Clauses T K) (R : Rep K ω)
    (L : Local T ω) {u v : T.L} (du : ∀ μ, T.der μ u = 0)
    (dv : ∀ μ, T.der μ v = 0) (pu : T.par u = u)
    {f g : Test} (s : SepA [f,g]) {r : ℝ} (hr : 0 < r) :
    let H := fun r : ℝ => ((r : ℂ) ^ 2)⁻¹ * ω [(u,dilate r f),(v,dilate r g)]
    HasDerivAt H (6 / (r : ℂ) * H r) r := by
  obtain ⟨a,b,d⟩ := sepA_two.1 s
  have sd : SepA [dilate r f,dilate r g] :=
    sepA_two.2 ⟨dilate_compact hr a,dilate_compact hr b,dilate_disjoint hr d⟩
  refine (scaled cl R u v s hr (Y := 0)
    (X := 6 * ω [(u,dilate r f),(v,dilate r g)]) ?_).congr_deriv ?_
  · rw [pair_euler L du dv pu sd]
    ring
  · ring

end AxialCurrent

#print axioms AxialCurrent.stationary_euler
#print axioms AxialCurrent.pair_euler
#print axioms AxialCurrent.stationary_slope
