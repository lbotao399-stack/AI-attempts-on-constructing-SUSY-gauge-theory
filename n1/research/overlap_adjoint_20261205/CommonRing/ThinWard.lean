import CommonRing.ThinRead
import CommonRing.ThinScale
import CommonRing.MovingSeparation

/-! Use the first two shell equations in Curl (11). Transfer the charge to the varied word before approximating the two primitive insertions. -/
noncomputable section
open Filter Topology
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 2400000

variable {D V : Type} [AddCommGroup V] [Module ℂ V] {A : CurlLine V} {F : ThinDensity A} {l : Filter D} {M : D → ℝ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Type} [AddCommGroup U] [Module ℂ U]
    (Q : U →ₗ[ℂ] E) (α : D → E)

structure ThinWard (F : ThinDensity A) (l : Filter D) (M : D → ℝ) (Q : U →ₗ[ℂ] E) (α : D → E) where
  I : Type
  test : I → D → E →ₗ[ℂ] ℂ
  limit : I → E →ₗ[ℂ] ℂ
  fixed : ∀ i x, Tendsto (fun n => test i n x) l (𝓝 (limit i x))
  detect : ∀ x, (∀ i, limit i x = 0) → x = 0
  vary : I → D → U →ₗ[ℂ] ℂ
  transfer : ∀ i n w, test i n (Q w) = -vary i n w
  read : I → D → ThinRead V
  calculus : ∀ i, ∀ᶠ n in l, ThinIBP F (read i n)
  u₁ : D → U
  u₂ : D → U
  leading : ∀ i, ThinError l M (fun n => (read i n).moment F 0 0 - test i n (α n))
  discarded : ∀ i, ThinError l M (fun n => (read i n).moment F 2 2)
  first : ∀ i, ThinError l M (fun n => (read i n).varied F 1 0 - vary i n (u₁ n))
  second : ∀ i, ThinError l M (fun n => (read i n).varied F 2 1 - vary i n (u₂ n))

variable {Q α} (T : ThinWard F l M Q α)

def ThinWard.primitive (n : D) := T.u₁ n + (1/2:ℂ) • T.u₂ n

omit [FiniteDimensional ℂ E] in
theorem ThinWard.tested (closed : A.bar 1 A.B = 0) (hM : Tendsto M l atTop) (i : T.I) :
    Tendsto (fun n => T.test i n (((M n ^ ((6:ℝ)/100):ℝ):ℂ) •
      (α n - Q (T.primitive n)))) l (𝓝 0) := by
  have a := (T.leading i).scaled hM
  have b := (T.discarded i).scaled hM
  have c := (T.first i).scaled hM
  have d := (T.second i).scaled hM
  have ht := (((b.sub d).const_mul (1/2:ℂ)).sub c).sub a
  simp only [sub_zero,mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [T.calculus i] with n hr
  have h₁ := hr.recurrence closed 0 0
  have h₂ := hr.recurrence closed 1 1
  norm_num at h₁ h₂
  rw [ThinWard.primitive,map_smul,map_sub,T.transfer,map_add,map_smul,h₁,
    show (T.read i n).moment F 2 2 =
      2 * (T.read i n).moment F 1 1 + (T.read i n).varied F 2 1 from by linear_combination -h₂]
  simp only [smul_eq_mul]
  ring

theorem ThinWard.small (closed : A.bar 1 A.B = 0) (hM : Tendsto M l atTop) :
    Tendsto (fun n => ((M n ^ ((6:ℝ)/100):ℝ):ℂ) • (α n - Q (T.primitive n))) l (𝓝 0) :=
  moving_separation T.test T.limit T.fixed T.detect _ (T.tested closed hM)

include T in
theorem ThinWard.projected (closed : A.bar 1 A.B = 0) (hM : Tendsto M l atTop) (P : Module.End ℂ E)
    (vanish : ∀ w, P (Q w) = 0) :
    Tendsto (fun n => ((M n ^ ((6:ℝ)/100):ℝ):ℂ) • P (α n)) l (𝓝 0) := by
  simpa only [Function.comp_def,map_zero,map_smul,map_sub,vanish,sub_zero] using
    ((P.continuous_of_finiteDimensional.tendsto 0).comp (T.small closed hM))

#print axioms XuGap.NativeSchwartz.ThinWard
#print axioms XuGap.NativeSchwartz.ThinWard.primitive
#print axioms XuGap.NativeSchwartz.ThinWard.tested
#print axioms XuGap.NativeSchwartz.ThinWard.small
#print axioms XuGap.NativeSchwartz.ThinWard.projected
end XuGap.NativeSchwartz
