import FreeActualOpenAmplitude
import Mathlib.MeasureTheory.Integral.Prod

/-! Fixed derivative wave L² majorants in the actual shell measure.
No particle-number bound N≤H (invalid for massless particles). The
finite producer only needs weighted polynomial energy estimates. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ComplexConjugate Matrix
open Matrix LatticeGap
namespace LinearJets.RadialGaussian

theorem spatialEmbed_bound(p:P3)(μ:Fin 4):|spatialEmbed p μ|≤energy p:=by
  have h:=energy(p:=p)
  have h₂:∀ i:Fin 3,|p i|≤energy p:=by
    intro i
    unfold energy
    apply (Real.le_sqrt (abs_nonneg _) (Finset.sum_nonneg fun j _=>mul_self_nonneg(p j))).2
    rw[sq_abs]
    simpa[pow_two] using Finset.single_le_sum (fun j _=>mul_self_nonneg(p j))(Finset.mem_univ i)
  fin_cases μ <;> simp[spatialEmbed,h₂,energy,Real.sqrt_nonneg]

theorem k_bound(p:P3)(μ:Fin 4):‖k p μ‖≤energy p:=by
  unfold k
  split
  · simp[energy,Real.sqrt_nonneg]
  · rw[norm_mul,Complex.norm_I,one_mul,Complex.norm_real]
    exact spatialEmbed_bound p μ

theorem derivativeWave_bound(p:P3)(ds:List(Fin 4)):
    ‖derivativeWave p ds‖≤(energy p)^ds.length:=by
  induction ds with
  | nil=>simp[derivativeWave]
  | cons μ ds ih=>
    simp only[derivativeWave,List.map_cons,List.prod_cons,norm_mul,List.length_cons,pow_succ] at *
    rw[mul_comm ((energy p)^ds.length)]
    exact mul_le_mul (k_bound _ _) ih (norm_nonneg _) (Real.sqrt_nonneg _)

theorem transverseColumn_bound(p:P3)(hp:p≠0)(μ:Fin 4)(i:Fin 3):
    ‖transverseColumn p μ i‖≤2:=by
  have hω:=energy_pos p hp
  unfold transverseColumn
  split
  · norm_num
  · have a:|(p i)|≤energy p:=by
      exact spatialEmbed_bound p(Fin.castSucc i)
    have b:=spatialEmbed_bound p μ
    have c:‖((p i:ℂ)*(spatialEmbed p μ:ℂ))/(energy p:ℂ)^2‖≤1:=by
      rw[norm_div,norm_mul,norm_pow,Complex.norm_real,Complex.norm_real,Complex.norm_real,abs_of_nonneg hω.le]
      apply (div_le_iff₀ (pow_pos hω _)).mpr
      simpa[pow_two] using mul_le_mul a b (abs_nonneg _) hω.le
    calc
      _≤‖(if i.val=μ.val then 1 else 0:ℂ)‖+
        ‖(p i:ℂ)*(spatialEmbed p μ:ℂ)/(energy p:ℂ)^2‖:=norm_sub_le _ _
      _≤1+1:=add_le_add (by split<;>simp) c
      _=2:=by norm_num

theorem curvatureWave_sq_bound(p:P3)(hp:p≠0)(ρ σ:Fin 4)(i:Fin 3):
    ‖curvatureWave p ρ σ i‖^2≤32*energy p:=by
  have hω:=energy_pos p hp
  have hU:‖curvColumn p ρ σ i‖≤4*energy p:=by
    unfold curvColumn
    calc
      _≤‖k p ρ*transverseColumn p σ i‖+‖k p σ*transverseColumn p ρ i‖:=norm_sub_le _ _
      _≤(energy p)*2+(energy p)*2:=by
        simp only[norm_mul]
        gcongr <;> first |exact k_bound _ _|exact transverseColumn_bound p hp _ _
      _=_:=by ring
  change ‖(Real.sqrt (2/energy p):ℂ)*curvColumn p ρ σ i‖^2≤_
  rw[norm_mul,mul_pow,Complex.norm_real,abs_of_nonneg(Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity)]
  calc
    _≤(2/energy p)*(4*energy p)^2:=by
      gcongr
    _=_:=by field_simp[hω.ne'];ring

/-- Every entry of an orthogonal projection has absolute value ≤1.
Use its own diagonal Gram identity, with no finite operator norm API. -/
theorem orthogonalProj_entry_bound {n:ℕ}(P:Matrix(Fin n)(Fin n)ℂ)
    (hH:Pᴴ=P)(hP:P*P=P)(i j:Fin n):‖P i j‖≤1:=by
  have diag(a:Fin n):∑ b:Fin n,‖P b a‖^2=(P a a).re:=by
    have h:=congrArg Complex.re (congrFun(congrFun(hH ▸ hP) a) a)
    simpa[Matrix.mul_apply,Matrix.conjTranspose_apply,map_sum,Complex.mul_re,
      Complex.conj_re,Complex.conj_im,Complex.norm_sq,Complex.sq_norm] using h
  have re0:(P j j).im=0:=by
    have h:=congrArg Complex.im (congrFun(congrFun hH j) j)
    simp[Matrix.conjTranspose_apply,Complex.conj_im] at h
    linarith
  have dj:(P j j).re≥0:=by rw[←diag];positivity
  have d2:‖P j j‖^2≤(P j j).re:=by
    rw[←diag]
    exact Finset.single_le_sum (fun a _=>sq_nonneg _) (Finset.mem_univ j)
  have z:‖P j j‖^2=((P j j).re)^2:=by
    rw[Complex.sq_norm,Complex.normSq_apply,re0];ring
  rw[z] at d2
  have dle:(P j j).re≤1:=by nlinarith
  have b:‖P i j‖^2≤(P j j).re:=by
    rw[←diag];exact Finset.single_le_sum (fun a _=>sq_nonneg _) (Finset.mem_univ i)
  nlinarith[norm_nonneg (P i j)]

theorem spinorWave_sq_bound(p:P3)(hp:p≠0)(α i:Fin 4):
    ‖spinorWave p α i‖^2≤2:=by
  unfold spinorWave
  rw[norm_mul,mul_pow,Complex.norm_real,abs_of_nonneg(Real.sqrt_nonneg _),
    Real.sq_sqrt (by norm_num)]
  have h:=orthogonalProj_entry_bound _ (spinProjector_hermitian p hp)(spinProjector_idempotent p hp)i α
  nlinarith[norm_nonneg (spinProjector p i α)]

theorem positivePhase_norm(p:P3)(t:ℝ)(x:P3):‖positivePhase p t x‖=
    Real.exp(-energy p*t):=by simp[positivePhase,Complex.norm_exp]

/-- Fixed even/odd derivative wave L² powers after time damping:
actual coordinate amplitudes, not an assumed global Fock mode map. -/
theorem even_at_bound {n:ℕ}(x:Fin n→R4)(a:Tagged n)(p:EvenMode)
    (hp:p.1≠0)(δ:ℝ)(hδ:δ≤x a.slot 3):
    ‖atEven x a p‖^2≤
      32*(energy p.1)^(2*(a.atom.1.weight-4)/2+1)*Real.exp(-2*δ*energy p.1):=by
  rcases a with ⟨j,⟨(⟨ds,ρ,σ⟩|⟨ds,α⟩),c⟩⟩
  · unfold atEven evenWave
    split
    · rw[norm_mul,norm_mul,mul_pow,mul_pow,positivePhase_norm,←Real.exp_nat_mul]
      have a:=derivativeWave_bound p.1 ds
      have b:=curvatureWave_sq_bound p.1 hp ρ σ p.2.2
      have c:=Real.exp_le_exp.mpr (show 2*(-energy p.1*x j 3)≤-2*δ*energy p.1 by
        nlinarith[energy_pos p.1 hp,hδ])
      have e:(2*((Letter.curv ds ρ σ).weight-4)/2+1)=2*ds.length+1:=by simp[Letter.weight];omega
      rw[e,pow_add,pow_one,pow_mul]
      calc
        _≤((energy p.1)^ds.length)^2*(32*energy p.1)*Real.exp(-2*δ*energy p.1):=by gcongr
        _=_:=by ring
    · simp
  · simp[atEven,evenWave];positivity

/-- Any integer power ω^q multiplied by positive damping is integrable
in d³p. Reduce to the actual scalar 1/ω integral, reserving half the
gap, including the low-energy endpoint. -/
theorem polynomial_shell_integrable(q:ℕ)(δ:ℝ)(hδ:0<δ):
    Integrable(fun p:P3=>(energy p)^q*Real.exp(-2*δ*energy p))shellMeasure:=by
  have h:=FreeScalarShellDerivatives.scalar_positive_damp_integrable δ hδ
  have h' : Integrable(fun p:P3=>Real.exp(-δ*energy p)/energy p) volume:=by
    have e:= (PiLp.volume_preserving_toLp (Fin 3)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin 3→ℝ)).measurableEmbedding
    simpa[FreeScalarShellDerivatives.omega,p3_norm] using e.2 h
  have hh:= (h'.const_mul (((q+1).factorial:ℝ)/δ^(q+1))).mono'
    (by unfold energy;fun_prop)
    (by filter_upwards[(show ∀ᵐ p:P3 ∂volume,p≠0 from by rw[ae_iff];simp)] with p hp
        have hω:=energy_pos p hp
        have e:=FreeScalarShellDerivatives.polynomial_heat_bound (q+1) δ (energy p) hδ hω.le
        rw[show -2*δ*energy p=(-δ*energy p)+(-δ*energy p) by ring,Real.exp_add]
        rw[Real.norm_eq_abs,abs_of_nonneg (by positivity)]
        calc
          _=(energy p)^(q+1)*Real.exp(-δ*energy p)*(Real.exp(-δ*energy p)/energy p):=by
            rw[pow_succ];field_simp[hω.ne'];ring
          _≤_:=by gcongr)
  exact hh.smul_measure (by simp[shellMeasure])

#print axioms LinearJets.RadialGaussian.curvatureWave_sq_bound
#print axioms LinearJets.RadialGaussian.orthogonalProj_entry_bound
#print axioms LinearJets.RadialGaussian.polynomial_shell_integrable
end LinearJets.RadialGaussian

namespace LinearJets.RadialGaussian
theorem odd_at_bound {n:ℕ}(x:Fin n→R4)(a:Tagged n)(p:OddMode)
    (hp:p.1≠0)(δ:ℝ)(hδ:δ≤x a.slot 3):
    ‖atOdd x a p‖^2≤
      2*(energy p.1)^(a.atom.1.weight-3)*Real.exp(-2*δ*energy p.1):=by
  rcases a with ⟨j,⟨(⟨ds,ρ,σ⟩|⟨ds,α⟩),c⟩⟩
  · simp[atOdd,oddWave];positivity
  · unfold atOdd oddWave
    split
    · rw[norm_mul,norm_mul,mul_pow,mul_pow,positivePhase_norm,←Real.exp_nat_mul]
      have a:=derivativeWave_bound p.1 ds
      have b:=spinorWave_sq_bound p.1 hp α p.2.2
      have c:=Real.exp_le_exp.mpr (show 2*(-energy p.1*x j 3)≤-2*δ*energy p.1 by
        nlinarith[energy_pos p.1 hp,hδ])
      rw[show (Letter.gluino ds α).weight-3=2*ds.length by simp[Letter.weight],pow_mul]
      calc
        _≤((energy p.1)^ds.length)^2*2*Real.exp(-2*δ*energy p.1):=by gcongr
        _=_:=by ring
    · simp

#print axioms LinearJets.RadialGaussian.odd_at_bound
end LinearJets.RadialGaussian
