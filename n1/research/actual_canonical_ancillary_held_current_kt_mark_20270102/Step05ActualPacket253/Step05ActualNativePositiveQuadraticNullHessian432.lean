import Step05ActualNativeHessianPolarStationary432

/-! A genuine nonnegative quadratic residual has zero mixed
Hessian in every zero-energy direction. Useful after exact
stationary Schur value subtraction, without any gauge-Ward input. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators
variable {X:Type}[NormedAddCommGroup X][NormedSpace ℝ X]

theorem rawTopNativeTwoMultilinearSmulLeft432(H:ContinuousMultilinearMap ℝ (fun _:Fin 2=>X) ℝ)
    (a:ℝ)(x y:X):H ![a•x,y]=a*H ![x,y]:=by
  have hu(t:X):Function.update ![x,y] 0 t=![t,y]:=by funext i;fin_cases i <;> simp [Function.update]
  simpa only [hu,smul_eq_mul] using H.map_update_smul ![x,y] 0 a x

theorem rawTopNativeTwoMultilinearSmulRight432(H:ContinuousMultilinearMap ℝ (fun _:Fin 2=>X) ℝ)
    (a:ℝ)(x y:X):H ![x,a•y]=a*H ![x,y]:=by
  have hu(t:X):Function.update ![x,y] 1 t=![x,t]:=by funext i;fin_cases i <;> simp [Function.update]
  simpa only [hu,smul_eq_mul] using H.map_update_smul ![x,y] 1 a y

theorem rawTopNativePositiveQuadraticNullHessian432(F:X→ℝ)(hF:ContDiffAt ℝ 3 F 0)
    (hPos:∀u:X,0 ≤ iteratedFDeriv ℝ 2 F 0 (fun _=>u))
    (w:X)(hw:iteratedFDeriv ℝ 2 F 0 (fun _=>w)=0)(u:X):
    iteratedFDeriv ℝ 2 F 0 (fun _=>w+u)=
      iteratedFDeriv ℝ 2 F 0 (fun _=>w)+iteratedFDeriv ℝ 2 F 0 (fun _=>u):=by
  let H:=iteratedFDeriv ℝ 2 F 0
  have hSym:=hF.isSymmSndFDerivAt (show minSmoothness ℝ 2≤3 by norm_num [minSmoothness])
  have hs:H ![w,u]=H ![u,w]:=hSym.iteratedFDeriv_cons
  have hdiag(v:X):(fun _:Fin 2=>v)=![v,v]:=by funext i;fin_cases i <;> rfl
  simp_rw [hdiag] at hPos hw ⊢
  change H ![w,w]=0 at hw
  change H ![w+u,w+u]=H ![w,w]+H ![u,u]
  let a:=H ![w,u]
  let b:=H ![u,u]
  have hb:0≤b:=hPos u
  have he(t:ℝ):H ![w+t•u,w+t•u]=2*t*a+t^2*b:=by
    rw [rawTopNativeTwoMultilinearAddLeft432,rawTopNativeTwoMultilinearAddRight432,
      rawTopNativeTwoMultilinearAddRight432,hw,rawTopNativeTwoMultilinearSmulLeft432,
      rawTopNativeTwoMultilinearSmulLeft432,rawTopNativeTwoMultilinearSmulRight432,
      rawTopNativeTwoMultilinearSmulRight432,←hs]
    unfold a b
    ring
  have hzero:a=0:=by
    have h:=hPos (w+(-(a/(b+1)))•u)
    change 0≤H ![w+(-(a/(b+1)))•u,w+(-(a/(b+1)))•u] at h
    rw [he] at h
    have hpos:0<(b+1)^2:=by positivity
    have hp:=mul_nonneg h hpos.le
    have hb1:b+1≠0:=by linarith
    have hh:(2*(-(a/(b+1)))*a+(-(a/(b+1)))^2*b)*(b+1)^2=-(b+2)*a^2:=by field_simp;ring
    rw [hh] at hp
    by_contra hn
    exact (not_le_of_gt (mul_pos (by linarith:0<b+2) (sq_pos_of_ne_zero hn))) (by linarith)
  have h:=he 1
  simpa [hzero,hw] using h
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePositiveQuadraticNullHessian432
