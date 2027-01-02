import ActualOldNativeFiniteOpLineJet432
import Mathlib.Analysis.Calculus.Deriv.Star
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 ActualOldNativeFiniteOpPrice432
open scoped Matrix BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]
structure ActualOldNativeFiniteOpLineJetBound432(A:ℝ→Op n)(t a b c:ℝ):Prop where
  a_nonneg:0≤a
  b_nonneg:0≤b
  c_nonneg:0≤c
  smooth:actualOldNativeOpLineC2_432 A
  value:ActualOldNativeFiniteOpPrice432 (A t) a
  first:ActualOldNativeFiniteOpPrice432 (actualOldNativeOpLineD1_432 A t) b
  second:ActualOldNativeFiniteOpPrice432 (actualOldNativeOpLineD2_432 A t) c
namespace ActualOldNativeFiniteOpLineJetBound432
variable {A B:ℝ→Op n}{t a b c d e f:ℝ}
theorem const (P:Op n)(t a:ℝ)(ha:0≤a)(hP:ActualOldNativeFiniteOpPrice432 P a):
    ActualOldNativeFiniteOpLineJetBound432 (fun _=>P) t a 0 0:=by
  refine ⟨ha,le_rfl,le_rfl,fun _ _=>contDiff_const,hP,?_,?_⟩
  · simp [ActualOldNativeFiniteOpPrice432,actualOldNativeOpLineD1_432]
  · simp [ActualOldNativeFiniteOpPrice432,actualOldNativeOpLineD2_432,iteratedDeriv_const]
theorem mono(h:ActualOldNativeFiniteOpLineJetBound432 A t a b c)(ha:a≤d)(hb:b≤e)(hc:c≤f):
    ActualOldNativeFiniteOpLineJetBound432 A t d e f:=
  ⟨h.a_nonneg.trans ha,h.b_nonneg.trans hb,h.c_nonneg.trans hc,h.smooth,h.value.mono ha,h.first.mono hb,h.second.mono hc⟩
theorem add(hA:ActualOldNativeFiniteOpLineJetBound432 A t a b c)(hB:ActualOldNativeFiniteOpLineJetBound432 B t d e f):
    ActualOldNativeFiniteOpLineJetBound432 (fun s=>A s+B s) t (a+d) (b+e) (c+f):=by
  have h1:actualOldNativeOpLineD1_432 (fun s=>A s+B s) t=actualOldNativeOpLineD1_432 A t+actualOldNativeOpLineD1_432 B t:=by
    ext i j
    simp only [actualOldNativeOpLineD1_432,Matrix.add_apply]
    exact deriv_fun_add ((hA.smooth i j).differentiable (by norm_num) t) ((hB.smooth i j).differentiable (by norm_num) t)
  have h2:actualOldNativeOpLineD2_432 (fun s=>A s+B s) t=actualOldNativeOpLineD2_432 A t+actualOldNativeOpLineD2_432 B t:=by
    ext i j
    simp only [actualOldNativeOpLineD2_432,Matrix.add_apply]
    exact iteratedDeriv_fun_add (hA.smooth i j).contDiffAt (hB.smooth i j).contDiffAt
  refine ⟨add_nonneg hA.a_nonneg hB.a_nonneg,add_nonneg hA.b_nonneg hB.b_nonneg,
    add_nonneg hA.c_nonneg hB.c_nonneg,fun i j=>(hA.smooth i j).add (hB.smooth i j),hA.value.add hB.value,
    ?_,?_⟩
  · rw [h1];exact hA.first.add hB.first
  · rw [h2];exact hA.second.add hB.second
theorem scale(h:ActualOldNativeFiniteOpLineJetBound432 A t a b c)(z:ℂ):
    ActualOldNativeFiniteOpLineJetBound432 (fun s=>z•A s) t (‖z‖*a) (‖z‖*b) (‖z‖*c):=by
  have h1:actualOldNativeOpLineD1_432 (fun s=>z•A s) t=z•actualOldNativeOpLineD1_432 A t:=by
    ext i j
    simp only [actualOldNativeOpLineD1_432,Matrix.smul_apply,smul_eq_mul]
    exact deriv_const_mul z ((h.smooth i j).differentiable (by norm_num) t)
  have h2:actualOldNativeOpLineD2_432 (fun s=>z•A s) t=z•actualOldNativeOpLineD2_432 A t:=by
    ext i j
    simp only [actualOldNativeOpLineD2_432,Matrix.smul_apply,smul_eq_mul]
    exact iteratedDeriv_const_mul_field z (fun s=>A s i j)
  refine ⟨mul_nonneg (norm_nonneg _) h.a_nonneg,mul_nonneg (norm_nonneg _) h.b_nonneg,
    mul_nonneg (norm_nonneg _) h.c_nonneg,fun i j=>contDiff_const.mul (h.smooth i j),h.value.scale z,?_,?_⟩
  · rw [h1];exact h.first.scale z
  · rw [h2];exact h.second.scale z
theorem adj(h:ActualOldNativeFiniteOpLineJetBound432 A t a b c):
    ActualOldNativeFiniteOpLineJetBound432 (fun s=>star (A s)) t a b c:=by
  have h1:actualOldNativeOpLineD1_432 (fun s=>star (A s)) t=star (actualOldNativeOpLineD1_432 A t):=by
    ext i j
    simp only [actualOldNativeOpLineD1_432,Matrix.star_apply]
    exact deriv.star
  have h2:actualOldNativeOpLineD2_432 (fun s=>star (A s)) t=star (actualOldNativeOpLineD2_432 A t):=by
    ext i j
    simp only [actualOldNativeOpLineD2_432,Matrix.star_apply,show (2:ℕ)=1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_zero,deriv.star']
  refine ⟨h.a_nonneg,h.b_nonneg,h.c_nonneg,?_,h.value.adj,?_,?_⟩
  · intro i j
    simp only [Matrix.star_apply]
    exact Complex.conjCLE.contDiff.comp (h.smooth j i)
  · rw [h1];exact h.first.adj
  · rw [h2];exact h.second.adj
theorem mul(hA:ActualOldNativeFiniteOpLineJetBound432 A t a b c)(hB:ActualOldNativeFiniteOpLineJetBound432 B t d e f):
    ActualOldNativeFiniteOpLineJetBound432 (fun s=>A s*B s) t (a*d) (b*d+a*e) (c*d+2*(b*e)+a*f):=by
  have h:=actualOldNativeOpLineProductJetPrice432 A B t hA.smooth hB.smooth a d b e c f
    hA.a_nonneg hB.a_nonneg hA.b_nonneg hB.b_nonneg hA.c_nonneg hB.c_nonneg
    hA.value hB.value hA.first hB.first hA.second hB.second
  exact ⟨mul_nonneg hA.a_nonneg hB.a_nonneg,add_nonneg (mul_nonneg hA.b_nonneg hB.a_nonneg) (mul_nonneg hA.a_nonneg hB.b_nonneg),
    add_nonneg (add_nonneg (mul_nonneg hA.c_nonneg hB.a_nonneg) (mul_nonneg (by norm_num) (mul_nonneg hA.b_nonneg hB.b_nonneg))) (mul_nonneg hA.a_nonneg hB.c_nonneg),actualOldNativeOpLineProductC2_432 A B hA.smooth hB.smooth,
    hA.value.mul hB.value hA.a_nonneg hB.a_nonneg,h.1,h.2⟩
theorem sum{I:Type}[DecidableEq I](F:I→ℝ→Op n)(s:Finset I)(t a b c:ℝ)
    (ha:0≤a)(hb:0≤b)(hc:0≤c)(h:∀i∈s,ActualOldNativeFiniteOpLineJetBound432 (F i) t a b c):
    ActualOldNativeFiniteOpLineJetBound432 (fun u=>∑i∈s,F i u) t (s.card*a) (s.card*b) (s.card*c):=by
  induction s using Finset.induction_on with
  | empty=>
    simp only [Finset.sum_empty,Finset.card_empty,Nat.cast_zero,zero_mul]
    apply const
    · exact le_rfl
    · simp [ActualOldNativeFiniteOpPrice432]
  | @insert i s hi ih=>
    simp only [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.cast_succ,add_mul,one_mul]
    rw [add_comm ((s.card:ℝ)*a) a,add_comm ((s.card:ℝ)*b) b,add_comm ((s.card:ℝ)*c) c]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j hj=>h j (Finset.mem_insert_of_mem hj)))
end ActualOldNativeFiniteOpLineJetBound432
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualOldNativeFiniteOpLineJetBound432.adj
#print axioms Step17Source.Occupied.Marked.ActualOldNativeFiniteOpLineJetBound432.sum
