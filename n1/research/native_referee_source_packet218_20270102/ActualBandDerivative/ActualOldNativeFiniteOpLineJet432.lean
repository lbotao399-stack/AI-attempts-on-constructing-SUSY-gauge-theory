import ActualOldNativeFiniteOpPrice432
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 ActualOldNativeFiniteOpPrice432
open scoped Matrix BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]
def actualOldNativeOpLineC2_432(A:ℝ→Op n):Prop:=
  ∀i j,ContDiff ℝ 2 (fun t=>A t i j)
def actualOldNativeOpLineD1_432(A:ℝ→Op n)(t:ℝ):Op n:=
  fun i j=>deriv (fun t=>A t i j) t
def actualOldNativeOpLineD2_432(A:ℝ→Op n)(t:ℝ):Op n:=
  fun i j=>iteratedDeriv 2 (fun t=>A t i j) t
theorem actualOldNativeLineSumJet432 {I:Type}[Fintype I](f:I→ℝ→ℂ)
    (hF:∀i,ContDiff ℝ 2 (f i))(t:ℝ):
    deriv (fun t=>∑i,f i t) t=∑i,deriv (f i) t ∧
    iteratedDeriv 2 (fun t=>∑i,f i t) t=∑i,iteratedDeriv 2 (f i) t:=by
  constructor
  · exact (HasDerivAt.fun_sum (u:=Finset.univ) (fun i _=>((hF i).differentiable (by norm_num) t).hasDerivAt)).deriv
  · exact iteratedDeriv_fun_sum (fun i _=>(hF i).contDiffAt)
theorem actualOldNativeOpLineProductD1_432(A B:ℝ→Op n)
    (hA:actualOldNativeOpLineC2_432 A)(hB:actualOldNativeOpLineC2_432 B)(t:ℝ):
    actualOldNativeOpLineD1_432 (fun t=>A t*B t) t=
      actualOldNativeOpLineD1_432 A t*B t+A t*actualOldNativeOpLineD1_432 B t:=by
  ext i j
  simp only [actualOldNativeOpLineD1_432,Matrix.mul_apply,Matrix.add_apply]
  rw [(actualOldNativeLineSumJet432 (fun k t=>A t i k*B t k j)
    (fun k=>(hA i k).mul (hB k j)) t).1,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [show (fun t=>A t i k*B t k j)=(fun t=>A t i k)*(fun t=>B t k j) from rfl,
    deriv_mul ((hA i k).differentiable (by norm_num) t) ((hB k j).differentiable (by norm_num) t)]
theorem actualOldNativeOpLineProductD2_432(A B:ℝ→Op n)
    (hA:actualOldNativeOpLineC2_432 A)(hB:actualOldNativeOpLineC2_432 B)(t:ℝ):
    actualOldNativeOpLineD2_432 (fun t=>A t*B t) t=
      actualOldNativeOpLineD2_432 A t*B t+(2:ℂ) • (actualOldNativeOpLineD1_432 A t*actualOldNativeOpLineD1_432 B t)+
      A t*actualOldNativeOpLineD2_432 B t:=by
  ext i j
  simp only [actualOldNativeOpLineD1_432,actualOldNativeOpLineD2_432,Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  rw [(actualOldNativeLineSumJet432 (fun k t=>A t i k*B t k j)
    (fun k=>(hA i k).mul (hB k j)) t).2,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [show (fun t=>A t i k*B t k j)=(fun t=>A t i k)*(fun t=>B t k j) from rfl,
    iteratedDeriv_mul (hA i k).contDiffAt (hB k j).contDiffAt]
  norm_num [Finset.sum_range_succ,iteratedDeriv_one,Nat.choose]
  ring
theorem actualOldNativeOpLineProductC2_432(A B:ℝ→Op n)
    (hA:actualOldNativeOpLineC2_432 A)(hB:actualOldNativeOpLineC2_432 B):
    actualOldNativeOpLineC2_432 (fun t=>A t*B t):=by
  intro i j
  simp only [Matrix.mul_apply]
  exact ContDiff.sum (fun k _=>(hA i k).mul (hB k j))
theorem actualOldNativeOpLineProductJetPrice432(A B:ℝ→Op n)(t:ℝ)
    (hA:actualOldNativeOpLineC2_432 A)(hB:actualOldNativeOpLineC2_432 B)
    (a b a1 b1 a2 b2:ℝ)(ha:0≤a)(hb:0≤b)(ha1:0≤a1)(hb1:0≤b1)(ha2:0≤a2)(hb2:0≤b2)
    (hA0:ActualOldNativeFiniteOpPrice432 (A t) a)(hB0:ActualOldNativeFiniteOpPrice432 (B t) b)
    (hA1:ActualOldNativeFiniteOpPrice432 (actualOldNativeOpLineD1_432 A t) a1)
    (hB1:ActualOldNativeFiniteOpPrice432 (actualOldNativeOpLineD1_432 B t) b1)
    (hA2:ActualOldNativeFiniteOpPrice432 (actualOldNativeOpLineD2_432 A t) a2)
    (hB2:ActualOldNativeFiniteOpPrice432 (actualOldNativeOpLineD2_432 B t) b2):
    ActualOldNativeFiniteOpPrice432 (actualOldNativeOpLineD1_432 (fun t=>A t*B t) t) (a1*b+a*b1) ∧
      ActualOldNativeFiniteOpPrice432 (actualOldNativeOpLineD2_432 (fun t=>A t*B t) t) (a2*b+2*(a1*b1)+a*b2):=by
  rw [actualOldNativeOpLineProductD1_432 A B hA hB,actualOldNativeOpLineProductD2_432 A B hA hB]
  constructor
  · exact (hA1.mul hB0 ha1 hb).add (hA0.mul hB1 ha hb1)
  · have h:ActualOldNativeFiniteOpPrice432 ((2:ℂ) • (actualOldNativeOpLineD1_432 A t*actualOldNativeOpLineD1_432 B t)) (2*(a1*b1)):=by
      simpa only [Complex.norm_ofNat] using (hA1.mul hB1 ha1 hb1).scale (2:ℂ)
    exact ((hA2.mul hB0 ha2 hb).add h).add (hA0.mul hB2 ha hb2)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLineSumJet432
#print axioms Step17Source.Occupied.Marked.actualOldNativeOpLineProductJetPrice432
