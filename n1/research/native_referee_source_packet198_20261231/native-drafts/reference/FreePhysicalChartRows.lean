import FreePhysicalDualSpan

/-! Exact physical positive-null spinor chart recovers all Weyl packet
reads from the actual positive one-pair mode rows. This is a span
statement, not a polarization normalization guess. -/
noncomputable section
open scoped BigOperators Matrix ComplexConjugate
open Matrix LatticeGap LatticeDag.RingSplit.FreeModel
open XuGap.ActualFiniteSU2OverlapU01
namespace LinearJets.RadialGaussian

def chartP(z:Fin 2→ℂ):P3:=
  ![-2*(z 0*conj(z 1)).re,2*(z 0*conj(z 1)).im,‖z 1‖^2-‖z 0‖^2]

def chartω(z:Fin 2→ℂ):ℝ:=‖z 0‖^2+‖z 1‖^2

theorem chartω_pos(z:Fin 2→ℂ)(hz:z≠0):0<chartω z:=by
  by_contra! h
  have a:‖z 0‖=0:=by nlinarith[sq_nonneg(‖z 0‖),sq_nonneg(‖z 1‖)]
  have b:‖z 1‖=0:=by nlinarith[sq_nonneg(‖z 0‖),sq_nonneg(‖z 1‖)]
  apply hz
  funext i;fin_cases i <;> simp[norm_eq_zero.mp a,norm_eq_zero.mp b]

theorem chart_energy(z:Fin 2→ℂ):energy(chartP z)=chartω z:=by
  unfold energy chartP chartω
  rw[Fin.sum_univ_three,show ‖z 0‖^2=Complex.normSq(z 0) from Complex.sq_norm _,
    show ‖z 1‖^2=Complex.normSq(z 1) from Complex.sq_norm _]
  have h:(-2*(z 0*conj(z 1)).re)^2+
      (2*(z 0*conj(z 1)).im)^2+
      (Complex.normSq(z 1)-Complex.normSq(z 0))^2=
        (Complex.normSq(z 0)+Complex.normSq(z 1))^2:=by
    simp[Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.normSq_apply]
    ring
  simp_rw[pow_two] at h
  rw[h,Real.sqrt_sq_eq_abs,abs_of_nonneg(add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))]

theorem chart_p_nonzero(z:Fin 2→ℂ)(hz:z≠0):chartP z≠0:=by
  intro h
  have e:=chart_energy z
  rw[h] at e
  simp[energy] at e
  linarith[chartω_pos z hz]

theorem chart_momentum(z:Fin 2→ℂ)(ν:Fin 4):
    (LinearJets.momentum ν).eval(physicalPoint z)=k(chartP z)ν:=by
  rw[show energy(chartP z)=chartω z from chart_energy z]
  fin_cases ν <;>
    simp[LinearJets.momentum,physicalPoint,chartP,chartω,k,spatialEmbed,μ,μb,
      MvPolynomial.eval_smul,MvPolynomial.eval_mul,Complex.mul_re,Complex.mul_im,
      Complex.sq_norm,Complex.normSq_apply,Complex.conj_re,Complex.conj_im]
  all_goals
    rw[←Complex.re_add_im(z 0),←Complex.re_add_im(z 1)] <;>
    simp[Complex.I_sq] <;> ring

def chartSpin(z:Fin 2→ℂ)(c:Bool)(α:Fin 4):ℂ:=
  (chirality c(LinearJets.spinor α)).eval(physicalPoint z)

def chartCurv(z:Fin 2→ℂ)(c:Bool)(ρ σ:Fin 4):ℂ:=
  (chirality c(curvatureSymbol ρ σ)).eval(physicalPoint z)

def diracShell(p:P3):Matrix(Fin 4)(Fin 4)ℂ:=∑ ν:Fin 4,k p ν • gammaSpin ν

theorem chart_spin_dirac(z:Fin 2→ℂ)(c:Bool):
    diracShell(chartP z).mulVec (chartSpin z c)=0:=by
  ext α
  fin_cases α <;> cases c <;>
    simp[diracShell,Matrix.mulVec,Matrix.dotProduct,←chart_momentum,chartSpin,
      LinearJets.spinor,LinearJets.momentum,chirality,physicalPoint,μ,μb,gammaSpin,
      Fin.sum_univ_four,Matrix.sum_apply,Matrix.smul_apply] <;> ring

theorem chart_curv_antisym(z:Fin 2→ℂ)(c:Bool)(ρ σ:Fin 4):
    chartCurv z c ρ σ= -chartCurv z c σ ρ:=by
  fin_cases ρ <;> fin_cases σ <;> cases c <;>
    simp[chartCurv,curvatureSymbol,chirality,physicalPoint,left,right,μ,μb] <;> ring

theorem chart_curv_maxwell(z:Fin 2→ℂ)(c:Bool)(σ:Fin 4):
    ∑ ρ:Fin 4,k(chartP z)ρ*chartCurv z c ρ σ=0:=by
  fin_cases σ <;> cases c <;>
    simp[←chart_momentum,chartCurv,curvatureSymbol,LinearJets.momentum,chirality,
      physicalPoint,left,right,μ,μb,Fin.sum_univ_four] <;> ring

theorem chart_curv_bianchi(z:Fin 2→ℂ)(c:Bool)(ρ σ τ:Fin 4):
    k(chartP z)ρ*chartCurv z c σ τ+
    k(chartP z)σ*chartCurv z c τ ρ+
    k(chartP z)τ*chartCurv z c ρ σ=0:=by
  fin_cases ρ <;> fin_cases σ <;> fin_cases τ <;> cases c <;>
    simp[←chart_momentum,chartCurv,curvatureSymbol,LinearJets.momentum,chirality,
      physicalPoint,left,right,μ,μb] <;> ring

/-- Pᵀ=(I+iγ3γ(p)/ω)/2. For any actual D(k) zero mode, this
projection acts identically. No dimension/rank assertion needed. -/
theorem spin_projection_kernel(p:P3)(hp:p≠0)(ψ:Fin 4→ℂ)
    (h:diracShell p *ᵥ ψ=0):(spinProjector p)ᵀ*ᵥψ=ψ:=by
  have hw:(energy p:ℂ)≠0:=by exact_mod_cast(energy_pos p hp).ne'
  have hrow:(spinProjector p)ᵀ=1+(1/(2*(energy p:ℂ)))•(gammaSpin 3*diracShell p):=by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp[spinProjector,diracShell,oldC,oldCinv,spatialSlash,spatialEmbed,k,
        gammaSpin,Matrix.mul_apply,Fin.sum_univ_four,Matrix.transpose_apply]
      <;> field_simp[hw]<;> ring
  rw[hrow,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,←Matrix.mulVec_mulVec,h]
  simp

theorem chart_spin_row_span(z:Fin 2→ℂ)(hz:z≠0)(c:Bool):
    ∃ a:Fin 4→ℂ,∀α,chartSpin z c α=∑ i:Fin 4,a i*spinorWave(chartP z)α i:=by
  let p:=chartP z
  let a:=fun i=>chartSpin z c i/(Real.sqrt 2:ℂ)
  refine⟨a,fun α=>?_⟩
  have h:=congrFun(spin_projection_kernel p(chart_p_nonzero z hz)(chartSpin z c)(chart_spin_dirac z c))α
  have hs:(Real.sqrt 2:ℂ)≠0:=by positivity
  simpa[a,spinorWave,Matrix.mulVec,Matrix.dotProduct,Matrix.transpose_apply,
    div_mul_cancel₀ _ hs,mul_assoc,mul_comm,mul_left_comm] using h.symm

def chartPolar(z:Fin 2→ℂ)(c:Bool)(i:Fin 3):ℂ:=
  chartCurv z c 3 (Fin.castSucc i)/k(chartP z)3

theorem chart_polar_transverse(z:Fin 2→ℂ)(hz:z≠0)(c:Bool):
    ∑ i:Fin 3,(chartP z i:ℂ)*chartPolar z c i=0:=by
  have h:=chart_curv_maxwell z c 3
  have hw:(energy(chartP z):ℂ)≠0:=by exact_mod_cast(energy_pos _ (chart_p_nonzero z hz)).ne'
  simp only[Fin.sum_univ_four,chart_curv_antisym z c _ 3] at h
  simp[chartPolar,k,spatialEmbed,Fin.sum_univ_three]
  field_simp[hw,Complex.I_ne_zero]
  simpa[k,spatialEmbed,chart_curv_antisym z c 3 3] using h

theorem chart_curv_wedge(z:Fin 2→ℂ)(hz:z≠0)(c:Bool)(ρ σ:Fin 4):
    chartCurv z c ρ σ=
      k(chartP z)ρ*(if h:σ.val<3 then chartPolar z c ⟨σ.val,h⟩ else 0)-
      k(chartP z)σ*(if h:ρ.val<3 then chartPolar z c ⟨ρ.val,h⟩ else 0):=by
  have h:=chart_curv_bianchi z c 3 ρ σ
  have hw:k(chartP z)3≠0:=by
    simp[k,energy_pos _ (chart_p_nonzero z hz) |>.ne']
  fin_cases ρ <;> fin_cases σ <;>
    simp[chartPolar,chart_curv_antisym z c _ 3] at h ⊢ <;>
    field_simp[hw] <;> ring_nf at h ⊢ <;> linear_combination h

theorem chart_curv_row_span(z:Fin 2→ℂ)(hz:z≠0)(c:Bool):
    ∃ a:Fin 3→ℂ,∀ρ σ,chartCurv z c ρ σ=
      ∑ i:Fin 3,a i*curvatureWave(chartP z)ρ σ i:=by
  let p:=chartP z
  let b:=chartPolar z c
  let C:ℂ:=(Real.sqrt(2/energy p):ℂ)
  have hC:C≠0:=by dsimp[C];exact_mod_cast(Real.sqrt_pos.mpr(by positivity : 0<2/energy p)).ne'
  refine⟨fun i=>b i/C,fun ρ σ=>?_⟩
  rw[chart_curv_wedge z hz c ρ σ]
  have trans:=chart_polar_transverse z hz c
  have row (a:Fin 4):∑ i:Fin 3,b i*transverseColumn p a i=
      if h:a.val<3 then b⟨a.val,h⟩ else 0:=by
    fin_cases a <;>
      simp[transverseColumn,spatialEmbed,Fin.sum_univ_three] <;>
      field_simp[show (energy p:ℂ)≠0 by exact_mod_cast(energy_pos _ (chart_p_nonzero z hz)).ne'] <;>
      ring_nf at trans ⊢ <;> linear_combination trans
  simp[chartPolar,curvatureWave,←Finset.mul_sum,←Finset.sum_mul,mul_assoc,C,hC,row,
    Finset.sum_sub_distrib]
  ring

#print axioms LinearJets.RadialGaussian.chart_energy
#print axioms LinearJets.RadialGaussian.chart_spin_row_span
#print axioms LinearJets.RadialGaussian.chart_curv_row_span
end LinearJets.RadialGaussian

namespace LinearJets.RadialGaussian
theorem chart_moment(z:Fin 2→ℂ)(ds:List(Fin 4)):
    (moment ds).eval(physicalPoint z)=derivativeWave(chartP z)ds:=by
  induction ds with
  | nil=>simp[moment,derivativeWave]
  | cons μ ds ih=>simp[moment,derivativeWave,chart_momentum,ih]

/-- Fixed coefficients depend on one momentum/chirality/color, never
on derivative order or on which finite basis/packet is being tested. -/
theorem physical_even_rows(z:Fin 2→ℂ)(hz:z≠0)(c:Fin 3)(hel:Bool):
    ∃ a:Fin 3×Fin 3→ℂ,∀ b:Factor,
      physicalRead z c hel(packet true b)=∑ i,a i*evenWave(chartP z)b i:=by
  obtain⟨u,hu⟩:=chart_curv_row_span z hz hel
  refine⟨fun i=>if i.1=c then u i.2 else 0,fun b=>?_⟩
  rcases b with ⟨(⟨ds,ρ,σ⟩|⟨ds,α⟩),d⟩
  · by_cases h:d=c
    · subst d
      simp[physicalRead,readWave,spinEval,chirality,packet,embedColour,multiply,
        evenWave,chart_moment,Fintype.sum_prod_type,chartCurv,hu,Finset.mul_sum,
        Finset.sum_mul,mul_assoc,mul_comm,mul_left_comm]
    · simp[physicalRead,readWave,spinEval,chirality,packet,embedColour,
        evenWave,Fintype.sum_prod_type,h,h.symm]
  · simp[packet,evenWave]

theorem physical_odd_rows(z:Fin 2→ℂ)(hz:z≠0)(c:Fin 3)(hel:Bool):
    ∃ a:Fin 3×Fin 4→ℂ,∀ b:Factor,
      physicalRead z c hel(packet false b)=∑ i,a i*oddWave(chartP z)b i:=by
  obtain⟨u,hu⟩:=chart_spin_row_span z hz hel
  refine⟨fun i=>if i.1=c then u i.2 else 0,fun b=>?_⟩
  rcases b with ⟨(⟨ds,ρ,σ⟩|⟨ds,α⟩),d⟩
  · simp[packet,oddWave]
  · by_cases h:d=c
    · subst d
      simp[physicalRead,readWave,spinEval,chirality,packet,embedColour,multiply,
        oddWave,chart_moment,Fintype.sum_prod_type,chartSpin,hu,Finset.mul_sum,
        Finset.sum_mul,mul_assoc,mul_comm,mul_left_comm]
    · simp[physicalRead,readWave,spinEval,chirality,packet,embedColour,
        oddWave,Fintype.sum_prod_type,h,h.symm]

#print axioms LinearJets.RadialGaussian.physical_even_rows
#print axioms LinearJets.RadialGaussian.physical_odd_rows
end LinearJets.RadialGaussian
