import Paper.HardSet
import YM.CF.Thera.Lawn
import YM.Extra.WILSON_STARTUP.Design
import YM.CF.Reef.Pole

/-! # The exact sixth-order plaquette correction for the adjoint flow -/

namespace Paper.Occupied
open Matrix YM.CF YM.CF.Lat YM.CF.SU YM.CF.Fock YM.CF.Index.Section
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
attribute [local instance] opCStarAlgebra
noncomputable section
variable {N : ℕ+}

open MeasureTheory Filter
open scoped Topology

theorem inverse_adjugate (u : E) : star (fund u) = adjugate (fund u) := by
  have l : star (fund u) * fund u = 1 := group.mat_star_mul u
  calc star (fund u)
    _ = star (fund u) * (fund u * adjugate (fund u)) := by rw [mul_adjugate,fund_det,one_smul,mul_one]
    _ = _ := by rw [← mul_assoc,l,one_mul]

theorem trace_inverse (u : E) : trace (star (fund u)) = trace (fund u) := by
  rw [inverse_adjugate,adjugate_fin_two]
  simp [trace_fin_two,add_comm]

theorem scalar_part (u : E) :
    fund u + star (fund u) = trace (fund u) • (1 : Op F) := by
  rw [inverse_adjugate,adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [trace_fin_two,add_comm]

theorem curvature_matrix (u : E) :
    group.colorMat (group.curvature u) = (1/2 : ℝ) • (fund u - star (fund u)) := by
  apply group.colorMat_project_self
  apply Thera.league.mpr
  change star ((1/2 : ℝ) • (fund u - star (fund u))) = -_ ∧
    trace ((1/2 : ℝ) • (fund u - star (fund u))) = 0
  rw [star_smul,star_trivial,star_sub,star_star,← neg_sub,smul_neg,trace_smul,
      trace_sub,trace_inverse,sub_self,smul_zero]
  exact ⟨rfl,rfl⟩

theorem trace_im (u : E) : (trace (fund u)).im = 0 := by
  have h := trace_inverse u
  rw [star_eq_conjTranspose,trace_conjTranspose] at h
  have t := congrArg Complex.im h
  rw [Complex.star_def,Complex.conj_im] at t
  linarith

theorem square_skew (u : E) :
    (fund u - star (fund u)) * (fund u - star (fund u)) =
      ((trace (fund u))^2-4) • (1 : Op F) := by
  have k : fund u * star (fund u) = 1 := group.mat_mul_star u
  have l : star (fund u) * fund u = 1 := group.mat_star_mul u
  have h : (fund u + star (fund u)) * (fund u + star (fund u)) =
      (trace (fund u))^2 • (1 : Op F) := by
    rw [scalar_part,smul_mul_assoc,mul_smul_comm,one_mul,smul_smul,pow_two]
  rw [add_mul,mul_add,mul_add,k,l] at h
  rw [sub_mul,mul_sub,mul_sub,k,l,sub_smul,← h]
  module

/-- The SU(2) curvature coordinate has squared norm 2p − p² at Wilson price p. -/
theorem curvature_price (u : E) :
    ‖group.curvature u‖^2 = 2*group.price u - group.price u ^ 2 := by
  have h := group.trace_color (group.curvature u) (group.curvature u)
  rw [real_inner_self_eq_norm_sq,curvature_matrix] at h
  change -(( ((1/2:ℝ) • (fund u - star (fund u))) * ((1/2:ℝ) • (fund u - star (fund u)))).trace.re) = (↑(2:ℕ) : ℝ) * ‖group.curvature u‖^2 at h
  rw [smul_mul_assoc,mul_smul_comm,square_skew,
    trace_smul,trace_smul,trace_smul] at h
  change _ = 2*(1-(trace (fund u)).re/(↑(2:ℕ) : ℝ))-(1-(trace (fund u)).re/(↑(2:ℕ) : ℝ))^2
  norm_num [trace_fin_two (1 : Op F),F,pow_two,Complex.mul_re,trace_im] at h ⊢
  linarith

theorem fourth_derivative {f : ℝ → ℝ} {q : ℝ}
    (h : ContDiffAt ℝ 4 f 0) (a : f 0 = 0)
    (b : ∀ᶠ x in 𝓝 (0:ℝ), 2*f x = f x*f x + x^2*q) :
    iteratedDeriv 4 f 0 = 3*q^2 := by
  have s : (fun x => 2*f x) =ᶠ[𝓝 (0 : ℝ)] f*f+(fun x => x^2*q) := b
  have z (n : ℕ) (hn : n ≤ 4) := by
    have c : ContDiffAt ℝ n f 0 := h.of_le (by exact_mod_cast hn)
    have d : ContDiffAt ℝ n (fun x : ℝ => x^2*q) 0 := by fun_prop
    have u := s.iteratedDeriv_eq n
    rw [iteratedDeriv_const_mul_field,iteratedDeriv_add (f:=f*f) (c.mul c) d,iteratedDeriv_mul c c,
      iteratedDeriv_mul_const_field (fun x => x^2),iteratedDeriv_pow] at u
    exact u
  have t : _root_.deriv f 0 = 0 := by
    have i := z 1 (by decide)
    norm_num [Finset.sum_range_succ,Nat.descFactorial,a] at i
    linarith
  have u : iteratedDeriv 2 f 0 = q := by
    have i := z 2 (by decide)
    norm_num [Finset.sum_range_succ,Nat.descFactorial,a,t] at i
    linarith
  have i := z 4 (by decide)
  norm_num [Finset.sum_range_succ,Nat.descFactorial,Nat.choose,a,t,u] at i
  linarith
open YM.WilsonStartup YM.Tensor
open scoped ContDiff

/-- Compute November's fourth-order tensor on the diagonal using
the local curvature inverse. The coefficient includes the factorial. -/
theorem quartic_price (x : group.Color) :
    YM.Tensor.diagonal (fourth group) x = ‖x‖^4/8 := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ x
  let f := inK group ∘ L
  have hp : ContDiffAt ℝ (↑(4:ℕ)) (inK group) 0 := inK_diff.of_le le_top
  have hf : ContDiffAt ℝ 4 f 0 := by
    apply ContDiffAt.comp (f:=L) (g:=inK group)
    · rw [map_zero]
      exact hp
    exact L.contDiff.contDiffAt
  have eq : ∀ᶠ t in 𝓝 (0:ℝ), 2*f t = f t*f t + t^2*‖x‖^2 := by
    have c : Tendsto L (𝓝 0) (𝓝 0) := (map_zero L) ▸ L.continuous.continuousAt.tendsto (x:=0)
    filter_upwards [c.eventually (recover_right group)] with t ht
    have z := curvature_price (recover group (L t))
    rw [ht] at z
    have u : ‖L t‖^2 = t^2*‖x‖^2 := by
      change ‖t • x‖^2 = _
      rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    rw [u] at z
    change 2*group.price (recover group (L t)) = _ * _ + _
    unfold f inK
    simp only [Function.comp_apply]
    linarith
  have e : f 0 = 0 := by simp [f,inK]
  have k := fourth_derivative hf e eq
  unfold f at k
  rw [iteratedDeriv_eq_iteratedFDeriv, YM.Next.Foundations.jets_linear L hp] at k
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,L,
    ContinuousLinearMap.toSpanSingleton_apply,one_smul] at k
  unfold fourth YM.Tensor.diagonal YM.Tensor.coeff
  rw [_root_.smul_apply,smul_eq_mul,k]
  norm_num [Nat.factorial]
  ring

/-- Exact remainder for every SU(2) matrix, including the nontrivial center. -/
theorem surplus_price (u : E) :
    surplus (G:=group) u = group.price u ^ 3 * (4 - group.price u) / 8 := by
  rw [surplus,quartic_price,show ‖group.curvature u‖^4 =
    (‖group.curvature u‖^2)^2 by ring,curvature_price]
  ring

theorem surplus_chord (u : E) :
    surplus (G:=group) u = group.chord u ^ 6 * (8 - group.chord u ^ 2) / 128 := by
  rw [surplus_price,show group.price u = group.chord u ^ 2 / 2 by
    rw [group.chord_price]; ring]
  ring

theorem surplus_echo (u : E) :
    surplus (G:=group) (YM.CF.Reef.qG u) = surplus (G:=group) u := by
  rw [surplus_price,surplus_price,YM.CF.Reef.cold]

theorem surplus_bounds (u : E) :
    group.chord u ^ 6 / 32 ≤ surplus (G:=group) u ∧
    surplus (G:=group) u ≤ group.chord u ^ 6 / 16 := by
  rw [surplus_chord]
  have h := pow_le_pow_left₀ (group.chord_nonneg u) (group.chord_le_two u) 2
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ group.chord u ^ 6 from by positivity)]
  linarith only [mul_nonneg (show 0 ≤ group.chord u ^ 6 from by positivity) (sq_nonneg (group.chord u))]

theorem modified_price (b : YM.RG.Clip) (u : E) :
    group.price u - Design.bulk b * surplus (G:=group) u =
    group.chord u ^ 2 / 2 - (1-b.direct) * (group.chord u ^ 6 * (8-group.chord u ^ 2) / 128) := by
  rw [surplus_chord,Design.bulk,group.chord_price]
  ring

theorem price_bounds (b : YM.RG.Clip) (p : b.direct ≤ 1) (u : E) :
    b.direct * group.price u ≤ group.price u - Design.bulk b * surplus (G:=group) u ∧
    group.price u - Design.bulk b * surplus (G:=group) u ≤ group.price u := by
  have k : 0 ≤ 1-b.direct := sub_nonneg.mpr p
  have n : 0 ≤ surplus (G:=group) u :=
    le_trans (by positivity) (surplus_bounds u).1
  have a : surplus (G:=group) u ≤ group.price u := by
    rw [surplus,quartic_price]
    exact (sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity))
  unfold Design.bulk
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left a k],sub_le_self _ (mul_nonneg k n)⟩
open YM.WilsonStartup YM.Wilson YM.CF.Reef YM.RG
open YM.Lattice (Face Per faceValue PlaqAxes)

/-- The real one-face expression in the initial gauge action. -/
def flowPrice (b : Clip) (u : E) : ℝ :=
  group.price u - Design.bulk b * surplus (G:=group) u

theorem flowPrice_continuous (b : Clip) : Continuous (flowPrice b) := by
  unfold flowPrice
  simp_rw [modified_price]
  have := group.continuous_chord
  fun_prop

theorem flowPrice_echo (b : Clip) (u : E) : flowPrice b (qG u) = flowPrice b u := by
  rw [flowPrice,flowPrice,surplus_echo,cold]

theorem sum_price (b : Clip) (U : Bkg N) :
    energy U - ∑ p : YM.Pressure.Cell N, Design.bulk b * residual group p U =
      ∑ p : Face (Per N), flowPrice b (faceValue U p) := by
  rw [energy,← Finset.sum_sub_distrib]
  rfl

/-- The CP average in the initial action is redundant for this representation. -/
theorem average_price (b : Clip) (U : Bkg N) :
    ((energy U - ∑ p : YM.Pressure.Cell N, Design.bulk b * residual group p U) +
      (energy (echo U) - ∑ p : YM.Pressure.Cell N, Design.bulk b * residual group p (echo U))) / 2 =
      ∑ p : Face (Per N), flowPrice b (faceValue U p) := by
  rw [sum_price,sum_price]
  simp_rw [faceValue,echo_t,flowPrice_echo]
  ring

theorem sum_continuous (b : Clip) (β : ℝ) :
    Continuous (fun U : Bkg N => β * ∑ p : Face (Per N), flowPrice b (faceValue U p)) := by
  exact continuous_const.mul (continuous_finsetSum _ fun p _ =>
    (flowPrice_continuous b).comp (continuous_travel ..))

theorem face_count (N : ℕ+) : Fintype.card (Face (Per (N*2))) = 96*N.val^4 := by
  have c : Fintype.card PlaqAxes = 6 := by decide
  change Fintype.card ((Fin 4 → ZMod (N*2).val) × PlaqAxes) = _
  rw [Fintype.card_prod,Fintype.card_fun,ZMod.card,Fintype.card_fin,c]
  simp only [PNat.mul_coe]
  norm_num
  ring

theorem action_bounds (b : Clip) (p : b.direct ≤ 1) (U : Bkg N) :
    b.direct * energy U ≤ ∑ i : Face (Per N), flowPrice b (faceValue U i) ∧
      (∑ i : Face (Per N), flowPrice b (faceValue U i)) ≤ energy U := by
  unfold energy
  rw [Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun _ _ => (price_bounds _ p _).1,
    Finset.sum_le_sum fun _ _ => (price_bounds _ p _).2⟩

/-- The accumulated logarithmic correction on the whole mask.
There are 96 N⁴ positive plaquettes on the fine links. -/
theorem difference_bounds (b : Clip) (p : b.direct ≤ 1)
    {β t : ℝ} (hβ : 0 ≤ β) (U : Bkg (N*2))
    (a : ∀ i, group.chord (faceValue U i) ≤ t) :
    0 ≤ β * energy U - β * (∑ i : Face (Per (N*2)), flowPrice b (faceValue U i)) ∧
    β * energy U - β * (∑ i : Face (Per (N*2)), flowPrice b (faceValue U i)) ≤
      6 * (N.val:ℝ)^4 * β * (1-b.direct) * t^6 := by
  refine ⟨sub_nonneg.mpr (mul_le_mul_of_nonneg_left (action_bounds _ p _).2 hβ),?_⟩
  rw [← sum_price,← mul_sub,sub_sub_cancel]
  have u := Finset.sum_le_card_nsmul (Finset.univ : Finset (Face (Per (N*2))))
    (fun i => Design.bulk b * residual group i U) ((1-b.direct)*(t^6/16))
    (fun i _ => mul_le_mul_of_nonneg_left
      ((surplus_bounds (faceValue U i)).2.trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (group.chord_nonneg _) (a i) 6)
        (by norm_num))) (sub_nonneg.mpr p))
  refine (mul_le_mul_of_nonneg_left u hβ).trans_eq ?_
  rw [Finset.card_univ,face_count,nsmul_eq_mul]
  push_cast
  ring

theorem local_correction (b : Clip) (p : b.direct ≤ 1) {t : ℝ}
    (u : E) (a : group.chord u ≤ t) :
    (1-(1-b.direct)*t^4/8) * group.price u ≤ flowPrice b u := by
  have c : surplus (G:=group) u ≤ t^4/8 * group.price u := by
    refine (surplus_bounds u).2.trans ?_
    rw [show group.price u = group.chord u ^ 2 / 2 by rw [group.chord_price]; ring]
    linarith only [mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (group.chord_nonneg u) a 4) (sq_nonneg (group.chord u))]
  unfold flowPrice Design.bulk
  linarith only [mul_le_mul_of_nonneg_left c (sub_nonneg.mpr p)]

end
end Paper.Occupied
