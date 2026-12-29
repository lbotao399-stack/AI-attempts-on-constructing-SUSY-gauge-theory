import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! The true nonlinear normalized quaternion mean uses g=sqrt(f)^-1.
Rather than treating a formal inverse-square-root as a new fit,
differentiate its exact real constraint f*g²=1 on the same branch. -/
noncomputable section
namespace XuGap.ActualStationaryRealNormalizer948
open Set Filter

theorem actual_normalizer_coefficients (f g f1 g1:ℝ→ℝ) (f2 g2 r:ℝ) (hr:0<r)
    (hf0:f 0=1) (hg0:g 0=1)
    (hf:∀ t∈Ioo (-r) r,HasDerivAt f (f1 t) t)
    (hg:∀ t∈Ioo (-r) r,HasDerivAt g (g1 t) t)
    (hf1:HasDerivAt f1 f2 0) (hg1:HasDerivAt g1 g2 0)
    (h:∀ t∈Ioo (-r) r,f t*g t*g t=1):
    g1 0= -(f1 0)/2 ∧ g2/2=3*(f1 0)^2/8-f2/4 := by
  have hz:(0:ℝ)∈Ioo (-r) r:=⟨by linarith,hr⟩
  let d:=fun t:ℝ=>f1 t*g t*g t+2*f t*g t*g1 t
  have e (t:ℝ) (ht:t∈Ioo (-r) r):d t=0:=by
    have H:=((hf t ht).mul (hg t ht)).mul (hg t ht)
    have HH:HasDerivAt (fun s=>f s*g s*g s) (d t) t:=by convert H using 1; dsimp [d]; ring
    have h0:HasDerivAt (fun _ :ℝ=>1) (d t) t:=
      HH.congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo (-r) r,isOpen_Ioo.mem_nhds ht,fun s hs=>(h s hs).symm⟩)
    exact h0.unique (hasDerivAt_const t (1:ℝ))
  have e0:=e 0 hz
  dsimp [d] at e0
  rw [hf0,hg0] at e0
  have hfirst:g1 0= -(f1 0)/2:=by linarith
  have dd:HasDerivAt d (f2*(g 0)^2+4*(f1 0)*(g 0)*(g1 0)+2*(f 0)*(g1 0)^2+2*f 0*g 0*g2) 0:=by
    have k:=(hf1.mul (hg 0 hz)).mul (hg 0 hz)
    have z:=(((hf 0 hz).mul (hg 0 hz)).mul hg1).const_mul 2
    convert k.add z using 1 <;> dsimp [d] <;> ring
  have dd0:HasDerivAt (fun _ :ℝ=>0) (f2*(g 0)^2+4*(f1 0)*(g 0)*(g1 0)+2*(f 0)*(g1 0)^2+2*f 0*g 0*g2) 0:=
    dd.congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo (-r) r,isOpen_Ioo.mem_nhds hz,fun s hs=>(e s hs).symm⟩)
  have hh:=dd0.unique (hasDerivAt_const 0 (0:ℝ))
  rw [hf0,hg0,hfirst] at hh
  exact ⟨hfirst,by nlinarith⟩

end XuGap.ActualStationaryRealNormalizer948
end
#print axioms XuGap.ActualStationaryRealNormalizer948.actual_normalizer_coefficients
