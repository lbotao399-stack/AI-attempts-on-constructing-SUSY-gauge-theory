import TargetReconstruction.FluxInputs.Nodes
import TargetReconstruction.WardInputs.Real

namespace TargetReconstruction.Flux
open Matrix Complex Paper
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 400000

namespace Algebra
open Ward.Real

variable {o : Ops (Field → ℂ)}

/-- On conjugate pairs the target action is fixed on a basis. -/
theorem rot_conj (h : ForTarget o) {A B : SL2} (e : IsConj A B) :
    o.rot (A,B) = targetOps.rot (A,B) := by
  apply LinearMap.ext
  intro v
  rw [label_sum (o.rot _) v,label_sum (targetOps.rot _) v]
  simp only [h.rot A B e, forTarget.rot A B e]

/-- An entire identity on conjugate pairs along the imaginary axis holds at one. -/
theorem rot_curve (h : ForTarget o) {a b : ℂ → SL2} (ha : Entire a) (hb : Entire b)
    (hc : ∀ t : ℝ, IsConj (a (t * I)) (b (t * I))) :
    o.rot (a 1,b 1) = targetOps.rot (a 1,b 1) := by
  apply LinearMap.ext
  intro v
  funext m
  let r : (Field → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj m
  apply sub_eq_zero.mp
  refine zero_at_one _ ((rot_entire o ha hb r v).sub (rot_entire targetOps ha hb r v)) ?_
  intro t
  change r (o.rot (a (t*I), b (t*I)) v) - r (targetOps.rot (a (t*I), b (t*I)) v) = 0
  rw [rot_conj h (hc t),sub_self]

/-- Independent transvections are endpoints of entire curves with conjugate values. -/
theorem transvection_pair (h : ForTarget o) {i j : Fin 2} (hij : i ≠ j) (c d : ℂ) :
    o.rot (SpecialLinearGroup.transvection hij c,SpecialLinearGroup.transvection hij d) =
    targetOps.rot (SpecialLinearGroup.transvection hij c,SpecialLinearGroup.transvection hij d) := by
  let t (a b z : ℂ) : SL2 :=
    SpecialLinearGroup.transvection hij (((1+z)*a + (1-z)*conj b)/2)
  have et (a b : ℂ) : Entire (t a b) := by
    intro u v
    simp only [t,SpecialLinearGroup.transvection_coe,Matrix.add_apply,Matrix.single_apply]
    split_ifs <;> fun_prop
  have e (a b : ℂ) : t a b 1 = SpecialLinearGroup.transvection hij a := by
    unfold t
    congr 1
    ring
  rw [← e c d, ← e d c]
  apply rot_curve h (et c d) (et d c)
  intro s
  unfold IsConj
  ext u v
  simp [t,SpecialLinearGroup.transvection_coe,Matrix.single_apply,Matrix.one_apply]
  have two : conj (2 : ℂ) = 2 := by rw [show (2 : ℂ) = 1+1 by norm_num,map_add,map_one]
  split_ifs <;> simp [two] <;> ring

/-- Multiplication extends the coefficient formula to the two independent groups. -/
theorem rot_target (h : ForTarget o) (A B : SL2) :
    o.rot (A,B) = targetOps.rot (A,B) := by
  have left (X : SL2) : o.rot (X,1) = targetOps.rot (X,1) := by
    induction X using Matrix.SL2.transvection_induction with
    | htransvec i j hij c =>
      simpa only [SpecialLinearGroup.transvection_coeff_zero] using transvection_pair h hij c 0
    | hmul X Y a b =>
      rw [show (X*Y,(1 : SL2)) = (X,1)*(Y,1) by simp, map_mul,map_mul,a,b]
  have right (X : SL2) : o.rot (1,X) = targetOps.rot (1,X) := by
    induction X using Matrix.SL2.transvection_induction with
    | htransvec i j hij c =>
      simpa only [SpecialLinearGroup.transvection_coeff_zero] using transvection_pair h hij 0 c
    | hmul X Y a b =>
      rw [show ((1 : SL2),X*Y) = (1,X)*(1,Y) by simp, map_mul,map_mul,a,b]
  rw [show (A,B) = (A,1)*(1,B) by simp, map_mul,map_mul,left,right]

/-- A label supported on strength fields has odd parity. -/
theorem odd_support (h : ForTarget o) (v : Field → ℂ) (hv : ∀ u, v (.bilinear u) = 0) :
    o.par v = -v := by
  have e := label_sum (LinearMap.id : (Field → ℂ) →ₗ[ℂ] (Field → ℂ)) v
  simp only [LinearMap.id_apply,field_sum,hv,zero_smul,Finset.sum_const_zero,zero_add] at e
  conv_lhs => rw [e]
  simp only [map_sum,map_smul,par_strength h,smul_neg,Finset.sum_neg_distrib]
  exact congrArg Neg.neg e.symm

end Algebra

/-- The current and its adjoint have only odd target labels. -/
theorem oddNode : OddNode := by
  intro V _ _ o o' j z y h μ α
  have p (v : Field → ℂ) (hv : ∀ u, v (.bilinear u) = 0) :
      o.par (j v) = -j v := by
    rw [Ops.par, ← h.rot]
    exact (congrArg j (Algebra.odd_support h.target v hv)).trans (map_neg j v)
  rw [← h.star]
  constructor
  · apply p
    intro u
    simp [current,unit,Finset.sum_apply]
  · apply p
    intro u
    simp [current,unit,map_smulₛₗ,h.target.star,Finset.sum_apply,conjugation]

end
end TargetReconstruction.Flux
