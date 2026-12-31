import TargetReconstruction.Rotation.ConeAlgebra
import TargetReconstruction.Rotation.ConeDifferences

/-! # Operator inequalities for translations, and the corresponding characters -/

namespace TargetReconstruction.Rotation.Cone
open Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {f : Space → ℂ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def step {B : Type} [AddCommGroup B] (T : Space → B) (t : ℝ) :=
  ∑ μ, (T ((2*t) • axis 3 + t • axis μ) + T ((2*t) • axis 3 + (-t) • axis μ) -
    (T ((2*t) • axis 3) + T ((2*t) • axis 3)))

lemma step_bound (t : ℝ) (ht : 0 ≤ t) (μ : Fin 4) :
    0 ≤ ((2*t) • axis 3 + t • axis μ) 3 ∧ 0 ≤ ((2*t) • axis 3 + (-t) • axis μ) 3 := by
  by_cases h : μ = 3
  · simp [h]; constructor <;> linarith
  · simp [axis,Ne.symm h,ht]

structure Rep (T : Space → H →L[ℂ] H) : Prop where
  one : T 0 = 1
  add : ∀ a b, 0 ≤ a 3 → 0 ≤ b 3 → T (a+b) = T a * T b
  adj : ∀ a, 0 ≤ a 3 → star (T a) = T (-flip a)
  bd : ∀ a, 0 ≤ a 3 → ‖T a‖ ≤ 1

private lemma makeRep (v : S → H) (iv : ∀ a b, ⟪v a, v b⟫_ℂ = f (b.val - flip a.val))
    (dn : DenseRange (Finsupp.linearCombination ℂ v))
    (bd : ∃ C, ∀ a : S, ‖f (a.val - flip a.val)‖ ≤ C) :
    ∃ T : Space → H →L[ℂ] H, Rep T ∧
      (∀ a b : S, T a.val (v b) = v (plus b a)) := by
  classical
  rw [← lin_zero] at dn
  let L := lin v origin
  let T (a : Space) := if h : 0 ≤ a 3 then (lin v ⟨a,h⟩).extendOfNorm L else 0
  have b (a : S) : ∀ x, ‖lin v a x‖ ≤ 1 * ‖L x‖ := fun x =>
    by rw [one_mul]; exact shift_contract v iv bd x a
  have act (a : S) (x) : T a.val (L x) = lin v a x := by
    rw [show T a.val = _ from dif_pos a.2]
    exact LinearMap.extendOfNorm_eq dn ⟨1,b a⟩ x
  have single (a b : S) : T a.val (v b) = v (plus b a) := by
    simpa [L,lin,Finsupp.linearCombination_single,origin,plus] using act a (.single b 1)
  have ext (A B : H →L[ℂ] H) (h : ∀ b, A (v b) = B (v b)) : A = B := by
    apply ContinuousLinearMap.ext
    intro x
    refine dn.induction_on x (isClosed_eq A.continuous B.continuous) fun y => ?_
    simp only [lin_zero, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,h]
  refine ⟨T, ⟨ext _ _ (fun b => ?_), ?_, ?_, ?_⟩, single⟩
  · simpa [origin,plus] using single origin b
  · intro a b ha hb
    apply ext
    intro c
    change T (a+b) _ = T a (T b _)
    rw [single ⟨a+b,add_nonneg ha hb⟩, single ⟨b,hb⟩, single ⟨a,ha⟩]
    exact congrArg v (Subtype.ext (by simp only [plus]; abel))
  · intro a ha
    apply ext
    intro c
    apply ext_inner_right ℂ
    intro y
    refine dn.induction_on y (isClosed_eq (by fun_prop) (by fun_prop)) fun x => ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
      act ⟨a,ha⟩, single ⟨-flip a,by simpa using ha⟩ c]
    simp only [lin, Finsupp.linearCombination_apply,Finsupp.sum,inner_sum,inner_smul_right,
      iv, plus,origin,flip_add,flip_neg,flip_flip,add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2; abel
  · intro a ha
    simp only [T,dif_pos ha]
    exact LinearMap.opNorm_extendOfNorm_le dn zero_le_one (b ⟨a,ha⟩)

private lemma step_symm {T : Space → H →L[ℂ] H} (r : Rep T) (t : ℝ) (ht : 0 < t) :
    IsSelfAdjoint (step T t) := by
  unfold IsSelfAdjoint step
  rw [star_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  obtain ⟨l,u⟩ := step_bound t ht.le μ
  rw [star_sub, star_add, star_add, r.adj _ l, r.adj _ u, r.adj _ (by simp [ht.le])]
  by_cases e : μ = 3
  · simp [e,add_comm]
  · simp [flip_space e, add_comm]

private lemma step_pos (v : S → H) (iv : ∀ a b, ⟪v a, v b⟫_ℂ = f (b.val - flip a.val))
    (dn : DenseRange (Finsupp.linearCombination ℂ v)) (hf : FiniteLap f)
    {T : Space → H →L[ℂ] H} (r : Rep T)
    (act : ∀ a b : S, T a.val (v b) = v (plus b a))
    (t : ℝ) (ht : 0 < t) : 0 ≤ step T t := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨step_symm r t ht, fun x => ?_⟩
  change 0 ≤ (⟪step T t x, x⟫_ℂ).re
  rw [← Complex.conj_re, inner_conj_symm]
  rw [← lin_zero] at dn
  refine dn.induction_on x (isClosed_le continuous_const (by fun_prop)) fun y => ?_
  obtain ⟨n,c,b,hb⟩ := lin_fin v y
  let a (i) := (b i).val + t • axis 3
  let w := lin v origin y
  have e (z : Space) (hz : 0 ≤ ((2*t) • axis 3 + z) 3) :
      ⟪w, T ((2*t) • axis 3 + z) w⟫_ℂ = test f c a z := by
    let s : S := ⟨_, hz⟩
    unfold w
    rw [hb, map_sum]
    simp only [map_smul, act s, inner_fin v iv, test, a, plus, s, origin, add_zero,
      flip_add, flip_smul, flip_axis, smul_neg]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 2; module
  convert hf t ht n c a (fun i => by simp [a,(b i).2]) using 2
  simp only [step, _root_.sum_apply, inner_sum,lap]
  refine Finset.sum_congr rfl fun μ _ => ?_
  obtain ⟨l,u⟩ := step_bound t ht.le μ
  have e0 := e 0 (by simp [ht.le])
  rw [add_zero] at e0
  dsimp only [w] at e e0
  simp only [_root_.sub_apply,_root_.add_apply,inner_sub_right,
    inner_add_right, diff,zero_smul,e _ l,e _ u,e0]
  rw [two_mul (test f c a 0)]

structure Char (g : Space → ℂ) : Prop where
  zero : g 0 = 1
  add : ∀ a b, 0 ≤ a 3 → 0 ≤ b 3 → g (a+b) = g a * g b
  adj : ∀ a, 0 ≤ a 3 → g (-flip a) = conj (g a)
  bd : ∀ a, 0 ≤ a 3 → ‖g a‖ ≤ 1
  pos : ∀ t, 0 < t → 0 ≤ (step g t).re

lemma compact_measure (hf : Pos f)
    (bd : ∃ C, ∀ a : S, ‖f (a.val - flip a.val)‖ ≤ C) (d : FiniteLap f) :
    ∃ (X : Type) (_ : MeasurableSpace X) (m : Measure X) (_ : IsFiniteMeasure m)
      (g : X → Space → ℂ), (∀ x, Char (g x)) ∧ (∀ a, Measurable fun x => g x a) ∧
      ∀ a, 0 ≤ a 3 → f a = ∫ x, g x a ∂m := by
  classical
  obtain ⟨H,ng,ip,cs,v,dn,iv⟩ := hilbert hf
  obtain ⟨T,r,act⟩ := makeRep v iv dn bd
  have comm (a b : S) : T a.val * T b.val = T b.val * T a.val := by
    rw [← r.add _ _ a.2 b.2,← r.add _ _ b.2 a.2,add_comm]
  obtain ⟨X,tx,cx,hx,π,γ,hγ,iso⟩ := exists_gelfand (fun a : S => T a.val) comm
    (fun a b => by rw [r.adj _ a.2]; exact comm (rev a) b)
  let G (a : Space) := if h : 0 ≤ a 3 then γ ⟨a,h⟩ else 0
  have eq (a : Space) (ha : 0 ≤ a 3) : π (G a) = T a := by
    simp only [G,dif_pos ha]; exact hγ ⟨a,ha⟩
  have inj : Function.Injective π := by
    intro u v e
    rw [← sub_eq_zero, ← norm_eq_zero, ← iso,map_sub,e,sub_self,norm_zero]
  letI : MeasurableSpace X := borel X
  haveI : BorelSpace X := ⟨rfl⟩
  obtain ⟨m,fin,_,hm⟩ := exists_measure π (v origin)
  refine ⟨X,_,m,fin,fun x a => G a x,fun x => ?_, fun a => (G a).continuous.measurable,
    fun a ha => ?_⟩
  · refine ⟨?_,?_,?_,?_,?_⟩
    · dsimp only; rw [show G 0 = 1 from inj (by rw [eq _ le_rfl, r.one,map_one])]; rfl
    · intro a b ha hb
      dsimp only
      rw [show G (a+b) = G a * G b from inj (by
        rw [eq _ (add_nonneg ha hb),map_mul,eq _ ha,eq _ hb,r.add _ _ ha hb])]; rfl
    · intro a ha
      dsimp only
      rw [show G (-flip a) = star (G a) from inj (by
        rw [eq _ (by simpa using ha),map_star,eq _ ha,r.adj _ ha])]; rfl
    · intro a ha
      apply ((G a).norm_coe_le_norm x).trans
      rw [← iso,eq a ha]; exact r.bd _ ha
    · intro t ht
      have e : π (step G t) = step T t := by
        unfold step
        rw [map_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        obtain ⟨l,u⟩ := step_bound t ht.le μ
        rw [map_sub,map_add,map_add,eq _ l,eq _ u,eq _ (by simp [ht.le])]
      have b := char_nonneg π iso (step G t) (e.symm ▸ step_pos v iv dn d r act t ht) x
      simpa only [step,ContinuousMap.sum_apply,ContinuousMap.add_apply,ContinuousMap.sub_apply] using b
  · rw [← hm,eq a ha,act ⟨a,ha⟩,iv]
    simp [plus,origin]

end
end TargetReconstruction.Rotation.Cone
