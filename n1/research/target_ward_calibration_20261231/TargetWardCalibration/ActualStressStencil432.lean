import ChargeCalibration.Stencil
import Mathlib.Tactic
import XuGap.ActualMicroscopicRowsU01

/-! The original V4 stress scalar stencils are literal Raw
dimension-four contractions in the old regulator. Gauge invariance
uses actual adjoint SO (3) coefficients. The clover and centered
Wilson difference are exactly those already used by Fields.polyAt. -/
noncomputable section
open scoped BigOperators Matrix ComplexConjugate
open LatticeGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01

namespace ChargeCalibration

theorem basisTrace (a b:Fin 3): traceReal (colorBasis a*colorBasis b)=
    if a=b then -2 else 0:=by
  fin_cases a<;>fin_cases b<;>
    norm_num [colorBasis,traceReal,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im]

theorem fundamental_unitary (u:SU2):star (fundamental u)*fundamental u=1:=
  u.val.property.1

theorem fundamental_unitary_other (u:SU2):fundamental u*star (fundamental u)=1:=
  u.val.property.2

theorem colorBasis_skew (a:Fin 3):star (colorBasis a)=-colorBasis a:=by
  ext i j
  fin_cases a<;>fin_cases i<;>fin_cases j<;>simp [colorBasis,Matrix.star_apply]

theorem colorBasis_tr (a:Fin 3):Matrix.trace (colorBasis a)=0:=by
  fin_cases a<;>simp [colorBasis,Matrix.trace,Fin.sum_univ_two]

def adjMatrix (u:SU2) (b:Fin 3):Mat2:=fundamental u*colorBasis b*star (fundamental u)

theorem adjMatrix_skew (u:SU2) (b:Fin 3):star (adjMatrix u b)=-adjMatrix u b:=by
  simp [adjMatrix,star_mul,colorBasis_skew,mul_assoc]

theorem adjMatrix_tr (u:SU2) (b:Fin 3):Matrix.trace (adjMatrix u b)=0:=by
  rw [adjMatrix,Matrix.trace_mul_comm (fundamental u*colorBasis b),←mul_assoc,
    fundamental_unitary,one_mul,colorBasis_tr]

theorem skew_trace_expand (M:Mat2) (hs:star M=-M) (ht:Matrix.trace M=0):
    M=∑ a:Fin 3,((-1/2:ℝ)*traceReal (colorBasis a*M):ℂ)•colorBasis a:=by
  have e (i j:Fin 2):conj (M j i)=-M i j:=by
    exact congrFun (congrFun hs i) j
  have h₀:=congrArg Complex.re (e 0 0)
  have h₁:=congrArg Complex.re (e 1 1)
  have h₂:=congrArg Complex.re (e 0 1)
  have h₃:=congrArg Complex.im (e 0 1)
  have t₀:=congrArg Complex.re ht
  have t₁:=congrArg Complex.im ht
  simp [Matrix.trace,Fin.sum_univ_two] at t₀ t₁
  simp at h₀ h₁ h₂ h₃
  ext i j
  fin_cases i<;>fin_cases j<;>
    apply Complex.ext<;>
    norm_num [colorBasis,traceReal,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_three,
      Complex.mul_re,Complex.mul_im,Matrix.smul_apply,Fin.isValue,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> linarith

theorem adjMatrix_expand (u:SU2) (b:Fin 3):
    adjMatrix u b=∑ a:Fin 3,(adjColor u a b:ℂ)•colorBasis a:=by
  rw [skew_trace_expand _ (adjMatrix_skew _ _) (adjMatrix_tr _ _)]
  apply Finset.sum_congr rfl;intro a _
  congr 1
  simp only [adjColor,adjMatrix,mul_assoc]
  push_cast
  ring

/-- Exact column orthogonality of actual adjColor, from trace
invariance of the finite color basis. No new SU (2) parametrization. -/
theorem adjColor_col (u:SU2) (b c:Fin 3):
    ∑ a:Fin 3,adjColor u a b*adjColor u a c=if b=c then 1 else 0:=by
  have htr:traceReal (adjMatrix u b*adjMatrix u c)=traceReal (colorBasis b*colorBasis c):=by
    unfold traceReal adjMatrix
    rw [show (fundamental u*colorBasis b*star (fundamental u))*
        (fundamental u*colorBasis c*star (fundamental u))=
        fundamental u*(colorBasis b*colorBasis c)*star (fundamental u) by
        simp [mul_assoc,←mul_assoc (star (fundamental u)),fundamental_unitary]]
    rw [Matrix.trace_mul_comm (fundamental u*(colorBasis b*colorBasis c)),
      ←mul_assoc,fundamental_unitary,one_mul]
  rw [adjMatrix_expand,adjMatrix_expand,Finset.sum_mul_sum] at htr
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul,traceReal,Matrix.trace_sum,
    Matrix.trace_smul,smul_eq_mul,Complex.re_sum,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,mul_zero,add_zero,sub_zero]
    at htr
  have hbt : ∀ a d : Fin 3, (Matrix.trace (colorBasis a * colorBasis d)).re =
      if a = d then -2 else 0 := fun a d => basisTrace a d
  simp_rw [hbt] at htr
  have hhtr : (∑ a : Fin 3, ∑ d : Fin 3, adjColor u a b * adjColor u d c *
      (if a = d then (-2 : ℝ) else 0)) = if b = c then (-2 : ℝ) else 0 := by
    convert htr using 1
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro d _
    ring
  have e: (∑ a:Fin 3,∑ d:Fin 3,adjColor u a b*adjColor u d c*
      (if a=d then (-2:ℝ) else 0))=(-2:ℝ)*∑a:Fin 3,adjColor u a b*adjColor u a c:=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_eq_single a]
    · simp;ring
    · intro d _ hd;simp [Ne.symm hd]
    · simp
  rw [e] at hhtr
  split_ifs at hhtr ⊢<;>linarith

def colorDotRaw (l r:Letter):Raw:=
  ∑ a:Fin 3,word [(l,a),(r,a)]

theorem colorDotRaw_dim_of_sum (l r:Letter) (n:ℕ) (h:l.weight+r.weight≤n):
    colorDotRaw l r∈polyDim n:=by
  constructor
  · apply Submodule.sum_mem
    intro a _
    apply Submodule.subset_span
    refine⟨[(l,a),(r,a)],by simp,by simpa [wordWeight] using h,rfl⟩
  · intro U
    unfold colorDotRaw
    simp only [map_sum,map_mul,word,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      turn,FreeAlgebra.lift_ι_apply]
    simp_rw [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext b
      rw [Finset.sum_comm]
    -- Two slot color matrices contract exactly into the Kronecker
    -- delta; FreeAlgebra preserves the original slot order.
    have e:∀b c:Fin 3,(∑ a:Fin 3,(adjColor U a b:ℂ)*(adjColor U a c:ℂ))=
        if b=c then 1 else 0:=by
      intro b c
      simpa only [Complex.ofReal_sum, Complex.ofReal_mul, apply_ite Complex.ofReal,
        Complex.ofReal_one, Complex.ofReal_zero] using congrArg Complex.ofReal (adjColor_col U b c)
    simp_rw [←Finset.sum_smul,e]
    simp

theorem colorDotRaw_dim (l r:Letter) (h:l.weight+r.weight≤8):
    colorDotRaw l r∈polyDim 8:=colorDotRaw_dim_of_sum l r 8 h

def scalarGaugeRaw (ρ σ τ υ:Fin 4):Raw:=colorDotRaw (.curv [] ρ σ) (.curv [] τ υ)
def scalarFermionRaw (α β μ:Fin 4):Raw:=colorDotRaw (.gluino [] α) (.gluino [μ] β)

theorem scalarGaugeRaw_dim (ρ σ τ υ:Fin 4):scalarGaugeRaw ρ σ τ υ∈polyDim 8:=
  colorDotRaw_dim _ _ (by norm_num [Letter.weight])

theorem scalarFermionRaw_dim (α β μ:Fin 4):scalarFermionRaw α β μ∈polyDim 8:=
  colorDotRaw_dim _ _ (by norm_num [Letter.weight])

/-- Cutoff-dependent coefficients absorb old t_N and h factors,
together with the exact lift row. No new field dictionary is used. -/
def scalarV4Raw (f:Fin 4→Fin 4→Fin 4→Fin 4→ℂ) (k:Fin 4→Fin 4→Fin 4→ℂ):Raw:=
  (∑ρ:Fin 4,∑σ:Fin 4,∑τ:Fin 4,∑υ:Fin 4,f ρ σ τ υ • scalarGaugeRaw ρ σ τ υ)+
  (∑α:Fin 4,∑β:Fin 4,∑μ:Fin 4,k α β μ • scalarFermionRaw α β μ)

theorem scalarV4Raw_dim (f:Fin 4→Fin 4→Fin 4→Fin 4→ℂ) (k:Fin 4→Fin 4→Fin 4→ℂ):
    scalarV4Raw f k∈polyDim 8:=by
  unfold scalarV4Raw
  apply Submodule.add_mem
  · apply Submodule.sum_mem;intro ρ _
    apply Submodule.sum_mem;intro σ _
    apply Submodule.sum_mem;intro τ _
    apply Submodule.sum_mem;intro υ _
    exact Submodule.smul_mem _ _ (scalarGaugeRaw_dim ρ σ τ υ)
  · apply Submodule.sum_mem;intro α _
    apply Submodule.sum_mem;intro β _
    apply Submodule.sum_mem;intro μ _
    exact Submodule.smul_mem _ _ (scalarFermionRaw_dim α β μ)

end ChargeCalibration

namespace ChargeCalibration
open LatticeGap LatticeDag XuGap.ActualFiniteSU2OverlapU01

theorem physicalWeight_cancel (a:ℝ) (ha:0<a) (l r:Letter) (hw:l.weight+r.weight=8):
    (a:ℂ)^4 * (((a^(-(l.weight:ℝ)/2):ℝ):ℂ)*
      ((a^(-(r.weight:ℝ)/2):ℝ):ℂ))=1:=by
  rw [←Complex.ofReal_mul,←Real.rpow_add ha]
  have ew:-(l.weight:ℝ)/2+ -(r.weight:ℝ)/2= -4:=by
    have he:(l.weight:ℝ)+(r.weight:ℝ)=8:=by exact_mod_cast hw
    linarith
  rw [ew,show (-4:ℝ)=-((4:ℕ):ℝ) by norm_num,Real.rpow_neg ha.le,Real.rpow_natCast]
  push_cast
  exact mul_inv_cancel₀ (pow_ne_zero _ (by exact_mod_cast ha.ne'))

theorem plain_colorDot_units {n:ℕ}[NeZero n] (a:ℝ) (ha:0<a) (U:Config n) (x:Site n)
    (l r:Letter) (hw:l.weight+r.weight=8):
    (a:ℂ)^4 • polyAt a U x (colorDotRaw l r)=
      ∑ c:Fin 3,factorAt U x (l,c)*factorAt U x (r,c):=by
  unfold colorDotRaw
  rw [map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro c _
  simp only [word,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    map_mul,polyAt,FreeAlgebra.lift_ι_apply,smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [mul_comm (((a^(-(r.weight:ℝ)/2):ℝ):ℂ)),physicalWeight_cancel a ha l r hw,one_smul]

theorem magnetic_colorDot_units {n:ℕ}[NeZero n] (a:ℝ) (ha:0<a) (U:Config n)
    (x:Site n) (l r:Letter) (hw:l.weight+r.weight=8):
    (a:ℂ)^4 • Magnetic.polyAt a U (Magnetic.embed x) (colorDotRaw l r)=
      ∑ c:Fin 3,Magnetic.down (Magnetic.coverFactor (Magnetic.lift U) (Magnetic.embed x) (l,c)*
        Magnetic.coverFactor (Magnetic.lift U) (Magnetic.embed x) (r,c)):=by
  unfold colorDotRaw
  rw [map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro c _
  simp only [word,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    Magnetic.polyAt,AlgHom.comp_apply,map_mul,FreeAlgebra.lift_ι_apply,map_smul,
    smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [mul_comm (((a^(-(r.weight:ℝ)/2):ℝ):ℂ)),physicalWeight_cancel a ha l r hw,one_smul]

theorem plain_gauge_units {n:ℕ}[NeZero n] (a:ℝ) (ha:0<a) (U:Config n) (x:Site n)
    (ρ σ τ υ:Fin 4):
    (a:ℂ)^4 • polyAt a U x (scalarGaugeRaw ρ σ τ υ)=
      ∑ c:Fin 3,algebraMap ℂ (Obs n)
        ((curvatureCoord U x ρ σ c:ℂ)*(curvatureCoord U x τ υ c:ℂ)):=by
  rw [scalarGaugeRaw,plain_colorDot_units a ha U x _ _ (by norm_num [Letter.weight])]
  simp [factorAt,map_mul]

theorem plain_fermion_units {n:ℕ}[NeZero n] (a:ℝ) (ha:0<a) (U:Config n) (x:Site n)
    (α β μ:Fin 4):
    (a:ℂ)^4 • polyAt a U x (scalarFermionRaw α β μ)=
      ∑ c:Fin 3,FreeAlgebra.ι ℂ (x,α,c)*row (wilsonDiff U μ (x,β,c)):=by
  rw [scalarFermionRaw,plain_colorDot_units a ha U x _ _ (by norm_num [Letter.weight])]
  simp [factorAt,spinDiffs,row,Matrix.one_apply]

/-- Contact diagonal of the centered derivative is exactly zero
at every actual side n≥2. Hence removing an auxiliary ultralocal
two-letter contact does not alter the X·∇X stress stencil. -/
theorem wilsonDiff_same_site_zero {n:ℕ}[NeZero n] (hn:2≤n) (U:Config n) (μ:Fin 4)
    (x:Site n) (α β:Fin 4) (a b:Fin 3):
    wilsonDiff U μ (x,α,a) (x,β,b)=0:=by
  have h:advance x μ≠x:=by
    intro eq
    have e:=congrArg (fun y=>coord y μ) eq
    have et:coord (advance x μ) μ=coord x μ+1:=by fin_cases μ<;>simp [coord,advance]
    rw [et] at e
    have e1:(1:Fin n)=0:=add_left_cancel (show coord x μ+(1:Fin n)=coord x μ+0 by simpa using e)
    have cv:=congrArg Fin.val e1
    rw [Fin.val_one',Nat.mod_eq_of_lt (by omega),Fin.val_zero] at cv
    omega
  simp [wilsonDiff,shift,h.symm,Matrix.star_apply]

def completeScalarV4 (f:Fin 4→Fin 4→Fin 4→Fin 4→ℂ) (k:Fin 4→Fin 4→Fin 4→ℂ)
    (t h:ℝ):Raw:=scalarV4Raw (fun ρ σ τ υ=>((t^2)⁻¹:ℂ)*f ρ σ τ υ)
      (fun α β μ=>((h^2)⁻¹:ℂ)*k α β μ)

theorem completeScalarV4_dim (f:Fin 4→Fin 4→Fin 4→Fin 4→ℂ) (k:Fin 4→Fin 4→Fin 4→ℂ)
    (t h:ℝ):completeScalarV4 f k t h∈polyDim 8:=
  scalarV4Raw_dim _ _

end ChargeCalibration
