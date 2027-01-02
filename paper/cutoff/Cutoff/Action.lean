import Cutoff.Stars
import Cutoff.Sources
import Cutoff.Excursion
import YM.CF.Thera.Lawn
import YM.Extra.WILSON_STARTUP.Curvature
import YM.Extra.WILSON_STARTUP.Design
import YM.CF.Reef.Pole

/-! # A single smooth cutoff equal to one on all sufficiently small hard events -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+}

open scoped ContDiff

/-- The outer support can be chosen below any positive radius, for
example below the index bound in Step 11. The inner radius is fixed
before choosing a depth, period or gauge coupling. -/
theorem plateau {ε : ℝ} (p : 0 < ε) :
    ∃ (c : SU2 → ℝ) (r : ℝ), IsCutoff c ∧ 0 < r ∧ (∀ g, size g ≤ r → c g = 1) ∧
      (∀ g, c g ≠ 0 → size g < ε) ∧ ∀ g, c g ≤ 1 := by
  let r : ℝ := min (ε/2) (1/2000)
  have v : 0 < r := lt_min (by positivity) (by norm_num)
  have e : 2*r ≤ ε := by linarith [show r ≤ ε/2 from min_le_left _ _]
  have u : 2*r ≤ 1/1000 := by linarith [show r ≤ 1/2000 from min_le_right _ _]
  let k (x : ℝ) := Real.smoothTransition ((x-2+4*r^2)/(3*r^2))
  have s : ContDiff ℝ ∞ k := (Real.smoothTransition.contDiff (n:=⊤)).comp
    (((contDiff_id.sub contDiff_const).add contDiff_const).div_const _)
  let c := fun g : SU2 => k (trace g.val).re
  have b (g : SU2) (h : size g ≤ r) : c g = 1 := by
    apply Real.smoothTransition.one_of_one_le
    rw [le_div_iff₀ (by positivity)]
    linarith [size_square g,pow_le_pow_left₀ (show 0 ≤ size g from norm_nonneg _) h 2]
  have q (g : SU2) (h : c g ≠ 0) : size g < 2*r := by
    by_contra! d
    apply h
    apply Real.smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg
      (by linarith [size_square g,pow_le_pow_left₀ (by positivity) d 2]) (by positivity)
  refine ⟨c,r,⟨⟨k,s,fun _ => rfl⟩,fun _ => Real.smoothTransition.nonneg _,?_,
    fun g h => (q g h).le.trans u⟩,v,b,fun g h => (q g h).trans_le e,
    fun _ => Real.smoothTransition.le_one _⟩
  rw [b 1 (by simpa [size] using v.le)]
  exact one_pos

end Paper.FermionFiber
end

/-! ## The smooth weight on the hard event in the normalization of the gauge flow -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+}

open Finset YM.CF

lemma card_faces (N : ℕ+) : Fintype.card (FineFace N) = (N*2:ℕ+).val^4 * 6 := by
  have h : Fintype.card YM.Lattice.PlaqAxes = 6 := by decide
  rw [Fintype.card_prod,h]
  have e (M : ℕ+) : Fintype.card (Lattice M) = M.val ^ 4 := by simp [Lattice,ZMod.card]
  exact congrArg (· * 6) (e (N*2))

lemma wilson_faces (β : ℝ) (c : SU2 → ℝ) (U : GaugeField (N*2)) :
    wilsonWeight β c U =
      ∏ p : FineFace N, factor β c (plaquette U p.1 p.2.val.1 p.2.val.2) := by
  rw [wilsonWeight,Fintype.prod_prod_type,Fintype.prod_prod_type]
  refine prod_congr rfl fun x _ => ?_
  let a := fun y : Fin 4 × Fin 4 => y.1 < y.2
  let f := fun y : Fin 4 × Fin 4 => factor β c (plaquette U x y.1 y.2)
  have b := prod_subtype (p:=a) (F:=inferInstanceAs (Fintype YM.Lattice.PlaqAxes)) (univ.filter a) (by simp) f
  rw [prod_filter] at b
  exact b

lemma face_price (U : GaugeField (N*2)) (p : FineFace N) :
    SU.group.price (YM.Lattice.faceValue (fun e => toE (U e)) p) =
      1 - (trace (plaquette U p.1 p.2.val.1 p.2.val.2).val).re / 2 := by
  obtain ⟨x,⟨⟨i,j⟩,d⟩⟩ := p
  have b := YM.Gauge.chord_price SU.group (YM.Lattice.faceValue (fun e => toE (U e))
    (x,⟨(i,j),d⟩))
  rw [flow_face U x i j d,size_square] at b
  dsimp only
  linarith

/-- The constant in the exponent counts all faces of the doubled
lattice. The sum is the unmodified Wilson energy. -/
theorem hard_action (β : ℝ) {c : SU2 → ℝ} {r t : ℝ}
    (a : ∀ g, size g ≤ r → c g = 1) (b : t ≤ r)
    {U : GaugeField (N*2)} (m : U ∈ hard N t) :
    wilsonWeight β c U = Real.exp (β * ((N*2:ℕ+).val^4 * 6:ℕ)) *
      Real.exp (-(β * ∑ p : FineFace N, SU.group.price (YM.Lattice.faceValue
        (fun e => toE (U e)) p))) := by
  have z (p : FineFace N) :
      factor β c (plaquette U p.1 p.2.val.1 p.2.val.2) =
        Real.exp (β - β * SU.group.price (YM.Lattice.faceValue (fun e => toE (U e)) p)) := by
    rw [factor,a _ (((hard_iff t U).mp m _ _ _ p.2.property).trans b),mul_one,face_price]
    congr 1
    ring
  simp_rw [wilson_faces,z]
  rw [←Real.exp_sum,sum_sub_distrib,←mul_sum,sum_const,card_univ,card_faces,
    nsmul_eq_mul,mul_comm _ β,sub_eq_add_neg,Real.exp_add]

end Paper.FermionFiber
end

/-! ## The exact curvature norm in the defining representation of SU(2) -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix YM YM.CF YM.WilsonStartup
open scoped Topology Matrix.Norms.L2Operator ComplexOrder

lemma curvature_matrix (g : SU2) :
    SU.group.colorMat (SU.group.curvature (toE g)) = (1/2:ℝ) • (g.val - star g.val) := by
  rw [Gauge.curvature]
  apply Gauge.colorMat_project_self
  apply Thera.league.mpr
  change star ((1/2:ℝ) • (g.val - star g.val)) = - ((1/2:ℝ) • (g.val - star g.val)) ∧
    trace ((1/2:ℝ) • (g.val - star g.val)) = 0
  constructor
  · rw [star_smul,star_trivial,star_sub,star_star,←neg_sub,smul_neg]
  rw [trace_smul,trace_sub,star_eq_conjTranspose,trace_conjTranspose,
    ←trace_real,show star (((trace g.val).re:ℝ):ℂ) = _ from Complex.conj_ofReal _,sub_self,smul_zero]

lemma skew_square (g : SU2) :
    (g.val - star g.val) * (g.val - star g.val) =
      ((trace g.val)^2 - 4) • (1:Matrix (Fin 2) (Fin 2) ℂ) := by
  have e : (star g.val + g.val) * (star g.val + g.val) =
      trace g.val ^ 2 • (1:Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [sum_star,smul_mul_assoc,mul_smul_comm,one_mul,smul_smul,pow_two]
  rw [sub_smul,←e]
  have k : (4:ℂ) • (1:Matrix (Fin 2) (Fin 2) ℂ) = 1 + 1 + 1 + 1 := by
    ext i j
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.add_apply]
    ring
  rw [k,sub_mul,mul_sub,mul_sub,add_mul,mul_add,mul_add,(unitary_su g).1,(unitary_su g).2]
  abel

theorem color_size (v : SU.E) :
    ‖SU.group.curvature v‖ ^ 2 =
      2 * SU.group.price v - SU.group.price v ^ 2 := by
  let g := ofE v
  have a := SU.group.trace_color (SU.group.curvature (toE g)) (SU.group.curvature (toE g))
  rw [real_inner_self_eq_norm_sq,curvature_matrix] at a
  change -(trace (((1/2:ℝ) • (g.val - star g.val)) * ((1/2:ℝ) • (g.val - star g.val)))).re =
    ((2:ℕ):ℝ) * ‖SU.group.curvature (toE g)‖ ^ 2 at a
  rw [smul_mul_assoc,mul_smul_comm,skew_square,trace_smul,trace_smul,trace_smul,trace_one,←trace_real] at a
  change ‖SU.group.curvature (toE g)‖ ^ 2 =
    2 * (1 - (trace g.val).re / ((2:ℕ):ℝ)) - (1 - (trace g.val).re / ((2:ℕ):ℝ))^2
  norm_num [Complex.real_smul,pow_two,Complex.mul_re,Complex.mul_im] at a ⊢
  linarith

end Paper.FermionFiber
end

/-! ## The fourth order term of the startup action -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix YM YM.CF YM.WilsonStartup
open scoped Topology Matrix.Norms.L2Operator ComplexOrder

/-- Differentiate the exact scalar equation twice on each factor.
At the fourth derivative only the middle term of the product survives. -/
lemma fourth_derivative {f : ℝ → ℝ} (s : ContDiffAt ℝ 4 f 0)
    (a : f 0 = 0) (b : iteratedDeriv 1 f 0 = 0) {q : ℝ}
    (e : (fun t => f t * f t) =ᶠ[𝓝 0] fun t => 2*f t - q*t^2) :
    iteratedDeriv 4 f 0 = 3 * (iteratedDeriv 2 f 0)^2 := by
  have d := e.iteratedDeriv_eq 4
  have v : ContDiffAt ℝ 4 (fun t : ℝ => q*t^2) 0 := by fun_prop
  rw [iteratedDeriv_fun_mul s s,iteratedDeriv_fun_sub (contDiffAt_const.mul s) v,
    iteratedDeriv_const_mul_field,iteratedDeriv_const_mul_field,iteratedDeriv_fun_pow_zero] at d
  norm_num [Finset.sum_range_succ,Nat.choose,b,a] at d
  linarith

/-- The curvature coordinates in the flow use the trace divided by
the dimension of the defining representation. -/
theorem fourth_term (x : SU.group.Color) :
    Tensor.diagonal (fourth SU.group) x = ‖x‖ ^ 4 / 8 := by
  let f (t : ℝ) := inK SU.group (t • x)
  have m : Tendsto (fun t : ℝ => t • x) (𝓝 0) (𝓝 0) :=
    by simpa using (show Continuous (fun t : ℝ => t • x) from by fun_prop).tendsto 0
  have r : (fun t => f t * f t) =ᶠ[𝓝 0] fun t => 2*f t - ‖x‖^2*t^2 := by
    filter_upwards [m.eventually (recover_right SU.group)] with t ht
    have c := color_size (recover SU.group (t • x))
    rw [ht,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at c
    unfold f inK
    linarith
  have s : ContDiffAt ℝ 4 f 0 := by
    have b : ContDiffAt ℝ 4 (fun t : ℝ => t • x) 0 := by fun_prop
    refine ContDiffAt.comp (g:=inK SU.group) 0 ?_ b
    rw [zero_smul]
    exact inK_diff.of_le le_top
  have w (j : ℕ) : iteratedDeriv j f 0 =
      Tensor.diagonal (iteratedFDeriv ℝ j (inK SU.group) 0) x :=
    Next.Foundations.iteratedDeriv_on_line (inK_diff.of_le le_top) x
  obtain ⟨u,v,l⟩ := inK_low (G:=SU.group)
  have h : iteratedDeriv 1 f 0 = 0 := by
    rw [w,Tensor.diagonal,iteratedFDeriv_one_apply,v]
    rfl
  have j : iteratedDeriv 2 f 0 = ‖x‖^2 := by
    rw [w,Tensor.diagonal,show (fun _ : Fin 2 => x) = ![x,x] by funext i; fin_cases i <;> rfl,
      l,real_inner_self_eq_norm_sq]
  have d := fourth_derivative s (by simp [f,u]) h r
  rw [j,w] at d
  unfold Tensor.diagonal at d
  rw [fourth,Tensor.diagonal,Tensor.coeff,_root_.smul_apply,smul_eq_mul,d]
  norm_num [Nat.factorial]
  ring

end Paper.FermionFiber
end

/-! ## The exact sixth order correction for every SU(2) matrix -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix YM YM.CF YM.WilsonStartup
open scoped Topology Matrix.Norms.L2Operator ComplexOrder

lemma price_bounds (v : SU.E) :
    0 ≤ SU.group.price v ∧ SU.group.price v ≤ 2 := by
  constructor
  · linarith [sq_nonneg (SU.group.chord v),SU.group.chord_price v]
  nlinarith [sq_nonneg ‖SU.group.curvature v‖,color_size v]

theorem surplus_price (v : SU.E) :
    surplus (G:=SU.group) v =
      SU.group.price v ^ 3 * (4 - SU.group.price v) / 8 := by
  rw [surplus,fourth_term,show ‖SU.group.curvature v‖ ^ 4 =
    (‖SU.group.curvature v‖ ^ 2)^2 by ring,color_size]
  ring

theorem surplus_chord (v : SU.E) :
    surplus (G:=SU.group) v =
      SU.group.chord v ^ 6 * (8 - SU.group.chord v ^ 2) / 128 := by
  rw [surplus_price,show SU.group.chord v ^ 6 = (SU.group.chord v ^ 2)^3 by ring,
    SU.group.chord_price]
  ring

theorem surplus_bounds (v : SU.E) :
    SU.group.chord v ^ 6 / 32 ≤ surplus (G:=SU.group) v ∧
      surplus (G:=SU.group) v ≤ SU.group.chord v ^ 6 / 16 := by
  have a : 0 ≤ SU.group.chord v ^ 6 := by positivity
  have b : SU.group.chord v ^ 2 ≤ 4 := by linarith [(price_bounds v).2,SU.group.chord_price v]
  rw [surplus_chord]
  constructor
  · linarith [mul_le_mul_of_nonneg_left b a]
  linarith [mul_nonneg a (sq_nonneg (SU.group.chord v))]

variable {n : YM.Lattice.Side} (U : Wilson.Config SU.group n)

lemma echo_energy : Wilson.energy (G:=SU.group) (n:=n) (Reef.echo U) = Wilson.energy U := by
  simp only [Wilson.energy,YM.Lattice.faceValue,Reef.echo_t,Reef.cold]

lemma echo_residual (p : WilsonStartup.Cell n) :
    residual SU.group p (Reef.echo U) = residual SU.group p U := by
  simp only [WilsonStartup.residual,surplus_price,YM.Lattice.faceValue,Reef.echo_t,Reef.cold]

end Paper.FermionFiber
end

/-! ## The action correction on disjoint transverse links -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix YM YM.CF YM.WilsonStartup
open scoped Topology Matrix.Norms.L2Operator ComplexOrder

open Finset
variable {N : ℕ+}

/-- The same sum as in the startup action, without its constant
coefficient. Each unoriented face has one increasing representative. -/
def correction (U : GaugeField (N*2)) : ℝ :=
  ∑ p : FineFace N, WilsonStartup.residual SU.group (n:=N*2) p (fun e => toE (U e))

lemma correction_echo (U : GaugeField (N*2)) :
    (∑ p : FineFace N, WilsonStartup.residual SU.group (n:=N*2) p
      (Reef.echo (fun e => toE (U e)))) = correction U :=
  sum_congr rfl fun _ _ => echo_residual _ _

lemma correction_nonneg (U : GaugeField (N*2)) : 0 ≤ correction U := by
  apply sum_nonneg
  intro p _
  exact le_trans (by positivity) (surplus_bounds _).1

lemma correction_le {t : ℝ} {U : GaugeField (N*2)} (h : U ∈ hard N t) :
    correction U ≤ ((N*2:ℕ+).val^4 * 6:ℕ) * (t^6 / 16 : ℝ) := by
  rw [← card_faces,← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_le_sum fun p _ => ?_
  refine (surplus_bounds _).2.trans ?_
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (SU.group.chord_nonneg _) (h p) 6)
    (by norm_num)

lemma correction_formula (U : GaugeField (N*2)) :
    correction U =
      ∑ p : FineFace N, let z := size (plaquette U p.1 p.2.val.1 p.2.val.2)
        z^6 * (8-z^2)/128 := by
  apply sum_congr rfl
  rintro ⟨x,⟨⟨i,j⟩,a⟩⟩ _
  rw [WilsonStartup.residual,surplus_chord,flow_face U x i j a]

lemma correction_ct : Continuous (correction (N:=N)) := by
  simp_rw [show correction (N:=N) = _ from funext (correction_formula (N:=N))]
  apply continuous_finsetSum
  intro p _
  have e : Continuous fun U : GaugeField (N*2) =>
      size (plaquette U p.1 p.2.val.1 p.2.val.2) :=
    ((continuous_subtype_val.comp (plaquette_continuous ..)).sub continuous_const).norm
  exact ((e.pow 6).mul (continuous_const.sub (e.pow 2))).div_const _

def starFaces (x : Lattice N) : Finset (FineFace N) :=
  univ.filter fun p => (p.1,p.2.val.1,p.2.val.2) ∈ incident x

lemma separate_stars (s : Finset (Lattice N)) : (s:Set (Lattice N)).PairwiseDisjoint starFaces := by
  intro x _ y _ d
  apply disjoint_left.mpr
  exact fun _ p q => disjoint_left.mp (incident_separate d)
    (mem_filter.mp p).2 (mem_filter.mp q).2

lemma star_charge {x : Lattice N} {r : ℝ} (a : 0 ≤ r)
    {U : GaugeField (N*2)} (h : U ∉ stars {x} r) :
    r^6 / 32 ≤ ∑ p ∈ starFaces x,
      WilsonStartup.residual SU.group (n:=N*2) p (fun e => toE (U e)) := by
  simp only [stars,Set.mem_setOf_eq,mem_singleton,forall_eq] at h
  push Not at h
  obtain ⟨z,i,j,d,m,b⟩ := h
  let p : FineFace N := (z,⟨(i,j),d⟩)
  have l : p ∈ starFaces x := mem_filter.mpr ⟨mem_univ _,m⟩
  refine le_trans ?_ (single_le_sum (fun _ _ => le_trans (by positivity)
    (surplus_bounds _).1) l)
  refine le_trans ?_ (surplus_bounds _).1
  rw [show p = (z,⟨(i,j),d⟩) from rfl,flow_face U z i j d]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ a b.le _) (by norm_num)

end Paper.FermionFiber
end
