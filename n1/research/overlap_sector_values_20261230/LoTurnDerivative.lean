import LoRadii
import LoAllBoosts
import LoReflectClaim

/-!
# Differentiate the identity only on the analytic test
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory LorentzGerm
namespace LorentzReflect
variable {T : Theory} {v : T.H} {G : ℝ → T.H} {δ : ℝ}

theorem turn_derivative (h : Test T G δ v) : ∃ w : T.H,
    HasDerivAt (fun s : ℝ => T.U.lor (boost s) v) w 0 ∧
    ∀ y t : ℝ, |t| < δ →
      HasDerivAt (fun x : ℝ => ⟪T.U.lor (boost y) v,G x⟫_ℂ)
        (-Complex.I * ⟪T.U.lor (boost y) w,G t⟫_ℂ) t := by
  obtain ⟨r,p,V,d,u,e⟩ := h
  obtain ⟨a,b⟩ := axes (T := T) (v := v) p d u
  refine ⟨_,b,?_⟩
  intro y t ht
  have j := transfer (T := T) (v := v) (G := G) p d u e ht
  have g : HasDerivAt (fun s : ℝ => V s) (deriv V 0) (t-t) := by simpa using a
  have g' : HasDerivAt (fun s : ℝ => V (s-t : ℝ)) (deriv V 0) t := by
    simpa only [Function.comp_def,one_smul] using g.scomp (h := fun x : ℝ => x-t) t ((hasDerivAt_id' t).sub_const t)
  let L := (T.U.lor (boost y)).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have k := HasDerivAt.inner ℂ (L.hasFDerivAt.comp_hasDerivAt t g') (hasDerivAt_const t (G t))
  rw [inner_zero_right,zero_add] at k
  rw [map_smul,inner_smul_left,map_neg,Complex.conj_I,neg_neg,← mul_assoc,neg_mul,
    Complex.I_mul_I,neg_neg,one_mul]
  apply k.congr_of_eventuallyEq
  have l : Tendsto (fun x => x-t) (𝓝 t) (𝓝 0) := by
    simpa using (continuous_id'.sub continuous_const : Continuous (fun x => x-t)).tendsto t
  filter_upwards [l.eventually j] with x hx
  have q := congrArg conj (hx y)
  simp only [inner_conj_symm,add_sub_cancel] at q
  exact q

#print axioms LorentzReflect.turn_derivative
end LorentzReflect
