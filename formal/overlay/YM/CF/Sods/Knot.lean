--@upstream 1 15
/-- The three boundary phases in one direction are `1`, `p` and the conjugate of `p`. -/
lemma ball_mid (N:Side)(d:Candle)(a:Axis)(g:Fin 1) : BallG N d (g,1) a=1:=by
 have h:(d a).val 0+(d a).val 1=0:=by simpa [SU.F,Fin.sum_univ_two] using (d a).property
 unfold BallG; rw [show rise d (g,1) a=0 from (by simp [rise,pulse,freqD,h])]; simp [pw,BZ.phase]
lemma ball_last (N:Side)(d:Candle)(a:Axis)(g:Fin 1) : BallG N d (g,2) a=star (BallG N d (g,0) a):=by
 have h0:(d a).val 0+(d a).val 1=0:=by simpa [SU.F,Fin.sum_univ_two] using (d a).property
 have h:(d a).val 1= -(d a).val 0:=by linarith
 unfold BallG; rw [star_pow]; congr 1
 rw [show rise d (g,2) a= -(rise d (g,0) a) from (by simp [rise,pulse,freqD,h])]
 simp [pw,BZ.phase,← Complex.exp_conj]
/-- The real part of the adjoint trace of the Wilson line that winds the torus in direction `a`. -/
def windTrace (N:Side)(d:Candle)(a:Axis):ℝ:=((matter ((waveG (d a))^(More N).val)).val.trace).re
lemma wind_ball (N:Side)(d:Candle)(a:Axis) : windTrace N d a=1+2*(BallG N d (0,0) a).re:=by
 unfold windTrace; rw [sir_t,Matrix.trace_diagonal,Fintype.sum_prod_type]
 simp only [univ_unique,Fin.default_eq_zero,Fin.isValue,sum_singleton]
 rw [show (∑ y:Fin 3,BallG N d ((0:Fin 1),y) a)=BallG N d (0,0) a+BallG N d (0,1) a+BallG N d (0,2) a from Fin.sum_univ_three _]
 rw [ball_mid,ball_last,Complex.add_re,Complex.add_re,Complex.one_re,Complex.star_def,Complex.conj_re]; ring
/-- If one Wilson line has adjoint trace at least `-3/4`, then no fermion mode is close to zero. -/
lemma clears :∃ A:ℝ,0<A∧A ≤2∧∀ (N:Side)(d:Candle)(a:Axis), -(3/4) ≤ windTrace N d a → Medal N d A:=by
 refine ⟨1/2,by norm_num,by norm_num,fun N d a h i=>⟨a,?_⟩⟩
 rw [wind_ball] at h
 have hu (x:Slot):‖BallG N d x a‖=1:=by unfold BallG; rw [norm_pow,pw_norm,one_pow]
 have key (z:ℂ)(hz:‖z‖=1)(hr:-(7/8) ≤ z.re): 1/2 ≤ ‖z+1‖:=by
  have h1:z.re*z.re+z.im*z.im=1:=by rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,hz]; norm_num
  refine (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp ?_
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]; simp only [Complex.add_re,Complex.one_re,Complex.add_im,Complex.one_im,add_zero]; nlinarith
 obtain ⟨g,i⟩:=i; obtain rfl:=Subsingleton.elim 0 g
 fin_cases i
 · refine key _ (hu _) ?_; change -(7/8) ≤ (BallG N d (0,0) a).re; linarith
 · change 1/2 ≤ ‖BallG N d (0,1) a+1‖; rw [ball_mid]; norm_num
 change 1/2 ≤ ‖BallG N d (0,2) a+1‖; refine key _ (hu _) ?_; rw [ball_last,Complex.star_def,Complex.conj_re]; linarith
--@upstream 32 53
