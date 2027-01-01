import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic

/-! A true stationary quadratic difference identifies the exact
mixed second derivative. No Hessian symmetry callback for a real
C^3 scalar: it follows from the actual differentiability. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators
variable {X:Type}[NormedAddCommGroup X][NormedSpace ℝ X]

theorem rawTopNativeTwoMultilinearAddLeft432(H:ContinuousMultilinearMap ℝ (fun _:Fin 2=>X) ℝ)
    (x y z:X):H ![x+y,z]=H ![x,z]+H ![y,z]:=by
  have hu(t:X):Function.update ![x,z] 0 t=![t,z]:=by
    funext i
    fin_cases i <;> simp [Function.update]
  simpa only [hu] using H.map_update_add ![x,z] 0 x y

theorem rawTopNativeTwoMultilinearAddRight432(H:ContinuousMultilinearMap ℝ (fun _:Fin 2=>X) ℝ)
    (x y z:X):H ![x,y+z]=H ![x,y]+H ![x,z]:=by
  have hu(t:X):Function.update ![x,y] 1 t=![x,t]:=by
    funext i
    fin_cases i <;> simp [Function.update]
  simpa only [hu] using H.map_update_add ![x,y] 1 y z

theorem rawTopNativeTwoHessianStationary432(F:X→ℝ)(hF:ContDiffAt ℝ 3 F 0)
    (v w:X)
    (hQ:iteratedFDeriv ℝ 2 F 0 (fun _=>v+w)=
      iteratedFDeriv ℝ 2 F 0 (fun _=>v)+iteratedFDeriv ℝ 2 F 0 (fun _=>w)):
    iteratedFDeriv ℝ 2 F 0 ![v,w]=0 ∧ iteratedFDeriv ℝ 2 F 0 ![w,v]=0:=by
  let H:=iteratedFDeriv ℝ 2 F 0
  have hSym:=hF.isSymmSndFDerivAt (show minSmoothness ℝ 2≤3 by norm_num [minSmoothness])
  have hs:H ![v,w]=H ![w,v]:=hSym.iteratedFDeriv_cons
  have hdiag(u:X):(fun _:Fin 2=>u)=![u,u]:=by funext i;fin_cases i <;> rfl
  simp_rw [hdiag] at hQ
  change H ![v+w,v+w]=H ![v,v]+H ![w,w] at hQ
  rw [rawTopNativeTwoMultilinearAddLeft432,rawTopNativeTwoMultilinearAddRight432,
    rawTopNativeTwoMultilinearAddRight432,←hs] at hQ
  have hz:H ![v,w]=0:=by linarith
  exact ⟨hz,hs.symm.trans hz⟩

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeTwoHessianStationary432
