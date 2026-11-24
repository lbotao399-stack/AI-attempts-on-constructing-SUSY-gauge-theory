-- SPDX-License-Identifier: Apache-2.0
import YM.Next.FOUNDATIONS.SU2
import YM.Gauge.Colors

/- The matrix generators, membership and spanning proof below are from
   YM/Examples/SU2.lean, public October submission b379615f559643d30b49fb2e05e1efb83d755fc8.
   They are private in that file. Only its foundational imports are required here. -/
set_option autoImplicit false
noncomputable section
namespace YM.OctoberReview
open Matrix Function Filter NormedSpace Asymptotics Next.Foundations
open scoped Topology Matrix.Norms.Frobenius BigOperators ContDiff Classical ComplexOrder

private abbrev M := Matrix (Fin 2) (Fin 2) ℂ
private abbrev G:= SUtwo
private abbrev A : M:= !![Complex.I,0;0,-Complex.I]
private abbrev B : M:= !![0,1;-1,0]
private abbrev C : M:= !![0,Complex.I;Complex.I,0]

private lemma lies (X:M) (hh:star X = -X)(ht:X*X= -(1:M))
    (h:∀ (c s:ℝ),s^2+c^2=1 → det (c • (1:M)+s • X)=1) : X∈ G.lie:= by
    let f(z:ℝ): M:= Real.cos z • (1:M)+ Real.sin z • X
    have hF : HasDerivAt f X 0:= by
        have hh:= ((Real.hasDerivAt_cos 0).smul_const (1:M)).add ((Real.hasDerivAt_sin 0).smul_const X); simpa using! hh
    refine G.tangent_generates (f:=f) hF (by change f 0 = (1:M); simp [f]) fun t=>?_
    let s:= Real.sin t; let c:= Real.cos t; have he:s^2+c^2=1:=Real.sin_sq_add_cos_sq t
    have hz: f t ∈ unitary M:= by
        apply Matrix.mem_unitaryGroup_iff.mpr
        change (c • (1:M)+ s • X) * star (c • (1:M)+ s • X)= _
        rw [star_add,star_smul,star_smul,star_one, hh]; simp_rw [star_trivial]; rw [mul_add,add_mul,add_mul, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,smul_mul_smul_comm,one_mul,one_mul,mul_one,mul_neg,ht];
        rw[neg_neg];
        conv_rhs=> rw [← one_smul ℝ (1:M),← he]
        module
    let x : GaugeU G.n := ⟨f t,hz⟩; have hx:x∈ G.imageGroup:= h c s he
    exact ⟨⟨x,hx⟩,rfl⟩

local macro "entry" : tactic => `(tactic| (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.star_eq_conjTranspose, Complex.star_def,A,B,C,Matrix.mul_apply,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im, Complex.neg_im]))
private lemma a_in : A∈ G.lie:=by
   apply lies (X:=A)
   · entry
   · entry
   intro c s he; rw [Matrix.det_fin_two]; norm_num [A,Complex.real_smul]; ring_nf; simp; exact_mod_cast ((add_comm (c^2) _).trans he : c^2+s^2=1)
private lemma b_in:B∈ G.lie:=by
   apply lies (X:=B)
   · entry
   · entry
   intro c s he; rw [Matrix.det_fin_two]; norm_num [B,Complex.real_smul];ring_nf; norm_cast; linarith only[he]
private abbrev comm(x y:M):M:=x*y-y*x
private lemma ab : comm A B=(2:ℝ) • C:=by unfold comm;rw [two_smul];entry
private lemma drank {L:Submodule ℝ M}{x:M}{c:ℝ}(h:c • x∈L)(he:c≠0):x∈L:=by simpa only[smul_smul,inv_mul_cancel₀ he,one_smul] using L.smul_mem c⁻¹ h
private lemma c_in:C∈ G.lie:=drank (c:=2) (ab ▸ (show comm A B∈G.lie from G.bracket_mem a_in b_in)) (by norm_num)

private lemma trzero(X:M)(ht:X∈ G.lie): X 0 0+X 1 1=0:=by
    let f(t:ℝ):= NormedSpace.exp (t • X)
    have hV:HasDerivAt f X 0:=by simpa only[zero_smul,NormedSpace.exp_zero,one_mul] using! hasDerivAt_exp_smul_const X (0:ℝ)
    have hv(t:ℝ):det (f t)=1:=by
        obtain ⟨q,hp⟩:= (show G.Generates X from ht) t
        change G.mat q=f t at hp; rw[← hp]; exact q.property
    have hh(i j:Fin 2):HasDerivAt (fun t=> f t i j) (X i j) 0:=by
        let A : M →L[ℝ] ℂ:= LinearMap.toContinuousLinearMap { toFun:=fun y=> y i j, map_add':=fun _ _ => rfl, map_smul':=fun _ _=> rfl }
        exact A.hasFDerivAt.comp_hasDerivAt _ hV
    have hz:= ((hh 0 0).mul (hh 1 1)).sub ((hh 0 1).mul (hh 1 0));
    have hH: HasDerivAt (fun t=> det (f t)) _ 0 := hz.congr_of_eventuallyEq (Eventually.of_forall (fun t=> Matrix.det_fin_two ..))
    simp_rw [hv] at hH; simpa only [show f 0=(1:M) by simp [f],Matrix.one_apply, ite_true, show ¬(1:Fin 2)=0 from by decide, show ¬(0:Fin 2)=1 from by decide, ite_false, zero_mul,mul_zero,one_mul,mul_one,sub_zero, zero_add, ↓reduceIte] using hH.unique (hasDerivAt_const ..)
private lemma express(X:M)(ht:X∈ G.lie):∃ a b c:ℝ, X=a • A+b • B+c • C:=by
    have he:= trzero X ht
    let a:=(X 0 0).im; let b:=(X 0 1).re; let c:=(X 0 1).im; refine ⟨a,b,c,?_⟩
    have hp(x y:Fin 2): (star (X y x))= -(X x y):= congr_fun (congr_fun (G.generates_skew ht) x) y
    have hX: (X 1 1)= -(X 0 0):= (neg_eq_iff_add_eq_zero.mpr he).symm
    have hY:(X 1 0)= -(star (X 0 1)):=by rw [hp,neg_neg]
    have hz: (X 0 0).re=0:=by have hu:=congr_arg Complex.re (hp 0 0); simp only [Complex.star_def,Complex.conj_re,Complex.neg_re] at hu;linarith only[hu]
    ext i j;fin_cases i<;> fin_cases j<;> simp [A,B,C,Complex.real_smul,hX,hY,a,b,c]<;> apply Complex.ext<;> simp[hz]


/-- The original three matrices give a real-linear parametrization of the full Lie algebra. -/
theorem su2_lie_dimension : SUtwo.lieDim = 3 := by
  let f : (Fin 3 → ℝ) →ₗ[ℝ] G.Alg :=
    { toFun := fun u => ⟨u 0 • A + u 1 • B + u 2 • C,
        G.lie.add_mem (G.lie.add_mem (G.lie.smul_mem _ a_in) (G.lie.smul_mem _ b_in))
          (G.lie.smul_mem _ c_in)⟩
      map_add' := by
        intro u v
        apply Subtype.ext
        change (u 0 + v 0) • A + (u 1 + v 1) • B + (u 2 + v 2) • C = _
        simp only [add_smul]
        change _ = (u 0 • A + u 1 • B + u 2 • C) + (v 0 • A + v 1 • B + v 2 • C)
        abel
      map_smul' := by
        intro r u
        apply Subtype.ext
        change (r * u 0) • A + (r * u 1) • B + (r * u 2) • C =
          r • (u 0 • A + u 1 • B + u 2 • C)
        simp only [smul_add, smul_smul] }
  have hi : Function.Injective f := by
    intro u v huv
    have h : u 0 • A + u 1 • B + u 2 • C = v 0 • A + v 1 • B + v 2 • C :=
      congrArg Subtype.val huv
    have h0 := congrArg (fun X : M => (X 0 0).im) h
    have h1 := congrArg (fun X : M => (X 0 1).re) h
    have h2 := congrArg (fun X : M => (X 0 1).im) h
    simp [A, B, C, Complex.real_smul] at h0 h1 h2
    funext i
    fin_cases i <;> assumption
  have hs : Function.Surjective f := by
    intro X
    obtain ⟨a, b, c, h⟩ := express X.val X.property
    exact ⟨![a, b, c], Subtype.ext h.symm⟩
  calc
    G.lieDim = Module.finrank ℝ (Fin 3 → ℝ) := (LinearEquiv.ofBijective f ⟨hi, hs⟩).finrank_eq.symm
    _ = 3 := by simp

/-- Evaluate the October centered-trace color coefficient in its own convention. -/
theorem su2_trace_color_factor :
    3 * (SUtwo.lieDim : ℝ) / Real.pi ^ 4 = 9 / Real.pi ^ 4 := by
  rw [su2_lie_dimension]
  norm_num

/-- Rewrite the target value without changing either the function or the approach filter. -/
theorem su2_trace_limit_of_color {ι : Type*} {l : Filter ι} {f : ι → ℝ}
    (h : Tendsto f l (𝓝 (3 * (SUtwo.lieDim : ℝ) / Real.pi ^ 4))) :
    Tendsto f l (𝓝 (9 / Real.pi ^ 4)) := by
  rwa [su2_trace_color_factor] at h

private theorem double_comm (X Y : M) (hx : X ∈ G.lie) (hy : Y ∈ G.lie) :
    X * (X * Y - Y * X) - (X * Y - Y * X) * X =
      (2 * (X * X).trace) • Y - (2 * (X * Y).trace) • X := by
  have hX : X 1 1 = -X 0 0 := (neg_eq_iff_add_eq_zero.mpr (trzero X hx)).symm
  have hY : Y 1 1 = -Y 0 0 := (neg_eq_iff_add_eq_zero.mpr (trzero Y hy)).symm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.diag, hX, hY] <;> ring

private theorem color_inner_trace (x y : G.Color) :
    ((4 * inner ℝ x y : ℝ) : ℂ) = -2 * (G.colorMat x * G.colorMat y).trace := by
  have h := G.trace_color x y
  change -_ = (2 : ℝ) * inner ℝ x y at h
  have hi := G.trace_color_real x y
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, hi]
  linarith

private theorem double_ad (x : G.Color) :
    G.ad x ∘ₗ G.ad x =
      (4 : ℝ) • ((innerSL ℝ x).toLinearMap.smulRight x)
        - (4 * inner ℝ x x) • LinearMap.id := by
  ext y : 1
  apply G.colorMat_injective
  change G.colorMat (G.ad x (G.ad x y)) =
    G.colorMat ((4 : ℝ) • (inner ℝ x y • x) - (4 * inner ℝ x x) • y)
  simp only [G.colorMat_ad]
  refine (double_comm (G.colorMat x) (G.colorMat y) (G.colorMat_mem x) (G.colorMat_mem y)).trans ?_
  simp only [map_sub, map_smul, ← mul_smul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, color_inner_trace]
  change (2 * (G.colorMat x * G.colorMat x).trace) * G.colorMat y i j -
      (2 * (G.colorMat x * G.colorMat y).trace) * G.colorMat x i j = _
  ring

/-- The SU(2) adjoint Casimir in the pinned defining-trace normalization. -/
theorem su2_casimir : SUtwo.casimir = 8 := by
  let b := EuclideanSpace.basisFun G.ColorIndex ℝ
  have h (i : G.ColorIndex) :
      LinearMap.trace ℝ G.Color (G.ad (b i) ∘ₗ G.ad (b i)) = -8 := by
    rw [double_ad, map_sub, map_smul, map_smul, LinearMap.trace_id,
      LinearMap.trace_smulRight, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
      b.inner_eq_one, G.colorIso.finrank_eq]
    change (4 : ℝ) * 1 - (4 * 1) * ↑G.lieDim = -8
    rw [su2_lie_dimension]
    norm_num
  change -(∑ i, LinearMap.trace ℝ G.Color (G.ad (b i) ∘ₗ G.ad (b i))) / G.lieDim = 8
  simp [h, su2_lie_dimension, Gauge.ColorIndex]

theorem su2_slope_constant : SUtwo.slopeConstant = 11 / (3 * Real.pi ^ 2) := by
  rw [Gauge.slopeConstant, su2_casimir]
  ring

end YM.OctoberReview

#print axioms YM.OctoberReview.su2_lie_dimension
#print axioms YM.OctoberReview.su2_trace_color_factor
#print axioms YM.OctoberReview.su2_trace_limit_of_color

#print axioms YM.OctoberReview.su2_casimir
#print axioms YM.OctoberReview.su2_slope_constant
