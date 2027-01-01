import FreeScalarShellDerivatives
import PhysicalWaveAmplitude

/-! Actual old reflected photon/Majorana pair Gram on the mass shell.
The old time index is 3 and old C is diag(−ε,+ε). This concerns the
normal-Wick free reference; no interacting matrix is assumed positive. -/
noncomputable section
open scoped BigOperators Matrix ComplexConjugate
open Matrix LatticeGap XuGap.ActualFiniteSU2OverlapU01
namespace LinearJets.RadialGaussian

def timeCoord(μ:Fin 4):ℂ:=if μ=3 then 1 else 0

theorem omega_sq(p:P3):(energy p:ℂ)^2=∑ i:Fin 3,(p i:ℂ)^2:=by
  norm_cast
  unfold energy
  rw [Real.sq_sqrt (Finset.sum_nonneg fun i _=>mul_self_nonneg(p i))]
  simp [pow_two]

theorem energy_pos(p:P3)(hp:p≠0):0<energy p:=by
  unfold energy
  apply Real.sqrt_pos.2
  by_contra! h
  apply hp
  funext i
  have e:=Finset.single_le_sum (fun j _=>mul_self_nonneg(p j)) (Finset.mem_univ i)
  nlinarith

theorem transverse_selfAdjoint(p:P3):(transverse p)ᴴ=transverse p :=by
  ext i j
  simp [transverse,Matrix.conjTranspose_apply,eq_comm]
  ring

theorem transverse_projection(p:P3)(hp:p≠0):
    transverse p*transverse p=transverse p:=by
  have hw:(energy p:ℂ)≠0:=by exact_mod_cast (energy_pos p hp).ne'
  ext i j
  simp [transverse,Matrix.mul_apply,sub_mul,mul_sub,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul]
  field_simp [hw]
  rw [omega_sq]
  ring_nf
  simp [pow_two]

def extendedP(p:P3)(a b:Fin 4):ℂ:=
  δ a b-timeCoord a*timeCoord b-(spatialEmbed p a:ℂ)*(spatialEmbed p b:ℂ)/(energy p:ℂ)^2

theorem transverseColumn_gram(p:P3)(hp:p≠0)(a b:Fin 4):
    ∑ i:Fin 3,conj(transverseColumn p a i)*transverseColumn p b i=extendedP p a b:=by
  have hw:(energy p:ℂ)≠0:=by exact_mod_cast (energy_pos p hp).ne'
  -- all-time rows zero, purely spatial rows are a column of P†P.
  fin_cases a <;> fin_cases b <;>
    simp [transverseColumn,extendedP,spatialEmbed,δ,timeCoord,Fin.sum_univ_three] <;>
      field_simp [hw] <;> rw [omega_sq,Fin.sum_univ_three] <;> ring

def curvColumn(p:P3)(ρ σ:Fin 4)(i:Fin 3):ℂ:=
  k p ρ*transverseColumn p σ i-k p σ*transverseColumn p ρ i

def oldDerMomentum(p:P3)(μ:Fin 4):ℂ:= -k p μ

theorem k_conj(p:P3)(μ:Fin 4):
    conj(k p μ)=timeSign μ*oldDerMomentum p μ:=by
  by_cases h:μ=3 <;> simp [k,oldDerMomentum,timeSign,h]

/-- Time-row and longitudinal projections cancel in the curvature
Gram, since k=i p−ω t and h=-k. Keep the signed metric δ_s, not δ. -/
theorem curvatureGram_projection_cancel(p:P3)(hp:p≠0)
    (ρ σ τ υ:Fin 4):
    (conj(k p ρ)*timeCoord σ-conj(k p σ)*timeCoord ρ)*
       (k p τ*timeCoord υ-k p υ*timeCoord τ)=
    ((conj(k p ρ)*(spatialEmbed p σ:ℂ)-conj(k p σ)*(spatialEmbed p ρ:ℂ))*
       (k p τ*(spatialEmbed p υ:ℂ)-k p υ*(spatialEmbed p τ:ℂ)))/(energy p:ℂ)^2:=by
  have hw:(energy p:ℂ)≠0:=by exact_mod_cast (energy_pos p hp).ne'
  have hk (a:Fin 4):k p a=Complex.I*(spatialEmbed p a:ℂ)-(energy p:ℂ)*timeCoord a:=by
    by_cases h:a=3
    · subst a; simp[k,timeCoord,spatialEmbed]
    · simp[k,timeCoord,h]
  simp_rw [hk,map_sub,map_mul,Complex.conj_I,Complex.conj_ofReal]
  have tc (a:Fin 4):conj(timeCoord a)=timeCoord a:=by simp[timeCoord];split<;>simp
  simp_rw [tc]
  field_simp[hw]
  ring_nf
  simp[Complex.I_sq]

theorem curvatureColumn_gram(p:P3)(hp:p≠0)(ρ σ τ υ:Fin 4):
    ∑ i:Fin 3,conj(curvColumn p ρ σ i)*curvColumn p τ υ i=
      -(timeSign ρ*timeSign σ)*
        (δ σ υ*oldDerMomentum p ρ*oldDerMomentum p τ-
         δ σ τ*oldDerMomentum p ρ*oldDerMomentum p υ-
         δ ρ υ*oldDerMomentum p σ*oldDerMomentum p τ+
         δ ρ τ*oldDerMomentum p σ*oldDerMomentum p υ):=by
  -- Expand P†P, insert P^E=δ_s+tt^T−p p^T/ω². The tt^T and
  -- longitudinal pieces cancel exactly by the previous theorem.
  have hP:=transverseColumn_gram p hp
  have hm(a b:Fin 4):extendedP p a b=
      timeSign a*δ a b+timeCoord a*timeCoord b-
        (spatialEmbed p a:ℂ)*(spatialEmbed p b:ℂ)/(energy p:ℂ)^2:=by
    unfold extendedP timeSign timeCoord δ
    split <;> split <;> split <;> split <;> simp_all <;> ring
  simp_rw [curvColumn,map_sub,map_mul,sub_mul,mul_sub,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul,hP,hm]
  rw [k_conj p ρ,k_conj p σ]
  have h:=curvatureGram_projection_cancel p hp ρ σ τ υ
  rw [k_conj p ρ,k_conj p σ] at h
  have sδ(a b:Fin 4):timeSign a*timeSign b*δ a b=δ a b:=by
    by_cases e:a=b
    · subst b; simp[timeSign,δ]; split <;> norm_num
    · simp[δ,e]
  unfold oldDerMomentum at *
  -- h eliminates the longitudinal subtraction before entry signs.
  have hw:(energy p:ℂ)≠0:=by exact_mod_cast (energy_pos p hp).ne'
  field_simp [hw] at h ⊢
  simp_rw [sδ]
  linear_combination h

theorem spinProjector_hermitian(p:P3)(hp:p≠0):
    (spinProjector p)ᴴ=spinProjector p:=by
  have hw:(energy p:ℂ)≠0:=by exact_mod_cast(energy_pos p hp).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp[spinProjector,oldC,oldCinv,spatialSlash,spatialEmbed,gammaSpin,
      Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_four] <;>
    field_simp[hw] <;> ring

theorem spinProjector_idempotent(p:P3)(hp:p≠0):
    spinProjector p*spinProjector p=spinProjector p:=by
  have hw:(energy p:ℂ)≠0:=by exact_mod_cast(energy_pos p hp).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp[spinProjector,oldC,oldCinv,spatialSlash,spatialEmbed,gammaSpin,
      Matrix.mul_apply,Fin.sum_univ_four] <;>
    field_simp[hw] <;> rw[omega_sq,Fin.sum_univ_three] <;>
      ring_nf <;> simp[Complex.I_sq]

/-- The old reflected spinor kernel shell density, including the
actual scalar normalization 2/ω and the derivative prefactor 1/2. -/
theorem spinor_shell_gram(p:P3)(hp:p≠0)(α β:Fin 4):
    ∑ i:Fin 4,conj(spinorWave p α i)*spinorWave p β i=
      (∑ a:Fin 4,∑ μ:Fin 4,∑ b:Fin 4,
        reflectionSpin α a*gammaSpin μ a b*oldDerMomentum p μ*oldCinv b β)/
          (energy p:ℂ):=by
  have h:(∑ i:Fin 4,conj(spinorWave p α i)*spinorWave p β i)=
      2*(spinProjector p α β):=by
    have q:=congrFun(congrFun(spinProjector_idempotent p hp) α) β
    rw[←spinProjector_hermitian p hp] at q
    simpa[spinorWave,Matrix.mul_apply,Matrix.conjTranspose_apply,map_mul,
      Real.sq_sqrt,Finset.mul_sum,←pow_two] using congrArg (fun z:ℂ=>2*z) q
  rw[h]
  have hw:(energy p:ℂ)≠0:=by exact_mod_cast(energy_pos p hp).ne'
  fin_cases α <;> fin_cases β <;>
    simp[spinProjector,reflectionSpin_explicit,oldC,oldCinv,spatialSlash,spatialEmbed,
      oldDerMomentum,k,gammaSpin,Matrix.mul_apply,Fin.sum_univ_four] <;>
    field_simp[hw] <;> ring

#print axioms LinearJets.RadialGaussian.curvatureColumn_gram
#print axioms LinearJets.RadialGaussian.spinor_shell_gram
end LinearJets.RadialGaussian

namespace LinearJets.RadialGaussian
open MeasureTheory FreeScalarShellDerivatives

theorem p3_norm(p:P3):‖WithLp.toLp 2 p‖=energy p:=by
  rw[EuclideanSpace.norm_eq]
  unfold energy
  simp[Real.norm_eq_abs,sq_abs,pow_two]

theorem p3_derMomentum(p:P3)(μ:Fin 4):
    momentum (WithLp.toLp 2 p) μ=oldDerMomentum p μ:=by
  unfold momentum omega oldDerMomentum k
  rw[p3_norm]
  fin_cases μ <;> simp[FreeScalarShellDerivatives.spatial,spatialEmbed]

theorem p3_linear(x:R4)(p:P3):
    shellLinear (WithLp.toLp 2 p) x= (x 3*energy p:ℝ)-
      Complex.I*∑ i:Fin 3,(x (Fin.castSucc i)*p i:ℝ):=by
  rw[shellLinear_apply,Fin.sum_univ_four]
  simp[p3_derMomentum,oldDerMomentum,k,spatialEmbed,Fin.sum_univ_three]
  ring

def shellH(p:P3)(x:R4):ℂ:=Complex.exp
  ((x 3*energy p:ℝ)-Complex.I*∑ i:Fin 3,(x (Fin.castSucc i)*p i:ℝ))

def shellDer(p:P3)(ds:List(Fin 4)):ℂ:=(ds.map(oldDerMomentum p)).prod

theorem scalar_shellP3(ds:List(Fin 4))(x:R4)(hx:x 3<0):
    partials ds scalar x=2*∫ p:P3,shellDer p ds*shellH p x/(energy p:ℂ) ∂shellMeasure:=by
  rw[scalar_partials_shell ds x hx]
  have equiv:=PiLp.volume_preserving_toLp (Fin 3)
  rw[←equiv.integral_comp (MeasurableEquiv.toLp 2 (Fin 3→ℝ)).measurableEmbedding]
  simp_rw[jet,FreeScalarShellDerivatives.coeff,p3_derMomentum,omega,p3_norm,p3_linear]
  unfold shellMeasure shellDer shellH
  rw[integral_smul_measure]
  simp only[ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
  have hπ:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp[hπ]
  ring

theorem shellDer_append(p:P3)(ds es:List(Fin 4)):
    shellDer p(ds++es)=shellDer p ds*shellDer p es:=by
  simp[shellDer,List.map_append,List.prod_append]

theorem shellDer_reflect(p:P3)(ds:List(Fin 4)):
    LatticeDag.Symmetry.sign 3 ds*shellDer p ds=conj(derivativeWave p ds):=by
  induction ds with
  | nil=>simp[shellDer,derivativeWave,LatticeDag.Symmetry.sign]
  | cons μ ds ih=>
    rw [LatticeDag.Symmetry.sign_cons]
    simp only[shellDer,derivativeWave,List.map_cons,List.prod_cons,map_mul] at *
    rw[←ih,k_conj]
    have e:(LatticeDag.Symmetry.dirSign 3 μ:ℂ)=timeSign μ:=by
      by_cases h:μ=3 <;> simp[LatticeDag.Symmetry.dirSign,timeSign,h]
    rw[e]
    ring

theorem shellDer_second(p:P3)(ds:List(Fin 4)):
    (-1:ℂ)^ds.length*shellDer p ds=derivativeWave p ds:=by
  induction ds with
  | nil=>simp[shellDer,derivativeWave]
  | cons μ ds ih=>
    simp only[shellDer,derivativeWave,List.map_cons,List.prod_cons,List.length_cons,pow_succ,oldDerMomentum] at *
    rw[←ih]
    ring

def reflectPair(p q:Factor)(x:R4):ℂ:=
  match p with
  | (.curv ds ρ σ,a)=>LatticeDag.Symmetry.sign 3 (ρ::σ::ds)*pairKernel p q x
  | (.gluino ds α,a)=>LatticeDag.Symmetry.sign 3 ds*
      ∑ β,reflectionSpin α β*pairKernel (.gluino ds β,a) q x

def refPairShell(p:P3)(a b:Factor):ℂ:=
  if isOdd a then ∑ i:Fin 3×Fin 4,conj(oddWave p a i)*oddWave p b i
  else ∑ i:Fin 3×Fin 3,conj(evenWave p a i)*evenWave p b i

theorem shellH_split(p:P3)(x y:R4):
    shellH p (flipR 3 x-y)=
      conj(positivePhase p (x 3) (fun i=>x(Fin.castSucc i)))*
        positivePhase p (y 3) (fun i=>y(Fin.castSucc i)):=by
  unfold shellH positivePhase
  rw[←Complex.exp_conj,←Complex.exp_add]
  congr 1
  simp[flipR_apply,dirSign,Fin.sum_univ_three]
  ring

/-- Single pair in the actual reflected word Gram. The factor
sqrt(2/ω) in curvatureWave is exactly the scalar shell normalization;
the spinor kernel's derivative 1/2 leaves the factor2 projector.
The p=0 point is Lebesgue null and no division claim there is needed.
This is the one-edge producer before finite partial-matching assembly. -/
theorem actual_reflected_pair_shell(a b:Factor)(x:R4)(hx:x 3<0):
    reflectPair a b x=∫ p:P3,refPairShell p a b*shellH p x ∂shellMeasure:=by
  rcases a with ⟨(⟨ds,ρ,σ⟩|⟨ds,α⟩),c⟩ <;>
  rcases b with ⟨(⟨es,τ,υ⟩|⟨es,β⟩),d⟩
  · -- curvature: scalar Hessian differentiated ds++es; split all
    -- factors, place signed reflected first momentum and unreflected
    -- second momentum. Exact 36-row matrix identity above.
    by_cases hcd:c=d
    · subst d
      unfold reflectPair pairKernel curvatureKernel
      simp_rw[partials_add_nz,partials_sub_nz,partials_const_mul_nz,
        ←partials_append]
      simp_rw[scalar_shellP3 _ _ hx]
      simp only[refPairShell,isOdd,if_false,evenWave,Fintype.sum_prod_type,
        Finset.sum_ite_eq',Finset.mem_univ,if_true]
      -- integrability: all expanded entries equal fixed shell jets;
      -- use finite integral linearity and coordinatewise congruence
      -- off the null singleton p=0.
      simp_rw[curvatureWave,curvColumn,sign_cons,shellDer_append]
      rw[←integral_const_mul]
      apply integral_congr_ae
      have hn : ∀ᵐ p:P3 ∂shellMeasure,p≠0:=by rw[ae_iff]; simp[shellMeasure]
      filter_upwards[hn] with p hp
      rw[curvatureColumn_gram p hp]
      simp[shellDer_reflect,shellDer_second,timeSign,dirSign]
      ring
    · simp[reflectPair,pairKernel,hcd,refPairShell,isOdd,evenWave]
  · simp[reflectPair,pairKernel,refPairShell,isOdd,evenWave]
  · simp[reflectPair,pairKernel,refPairShell,isOdd,oddWave]
  · by_cases hcd:c=d
    · subst d
      unfold reflectPair pairKernel
      simp_rw[partials_congr_nz (fun y hy=>spinor_gradient_formula _ _ y hy),
        partials_const_mul_nz,partials_sum_nz,←partials_append]
      simp_rw[scalar_shellP3 _ _ hx,shellDer_append]
      simp only[refPairShell,isOdd,if_true,oddWave,Fintype.sum_prod_type,
        Finset.sum_ite_eq',Finset.mem_univ]
      rw[←integral_const_mul]
      apply integral_congr_ae
      -- after moving all fixed finite matrices inside the integral,
      -- use actual spinor_shell_gram and derivative signs.
      have hn : ∀ᵐ p:P3 ∂shellMeasure,p≠0:=by rw[ae_iff]; simp[shellMeasure]
      filter_upwards[hn] with p hp
      rw[spinor_shell_gram p hp]
      simp[shellDer_reflect,shellDer_second]
      ring
    · simp[reflectPair,pairKernel,hcd,refPairShell,isOdd,oddWave]

#print axioms LinearJets.RadialGaussian.scalar_shellP3
#print axioms LinearJets.RadialGaussian.actual_reflected_pair_shell
end LinearJets.RadialGaussian
