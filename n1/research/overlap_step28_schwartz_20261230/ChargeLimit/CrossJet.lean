import ChargeLimit.MassIntegral
import Paper.Duality

/-! Absolute coefficient control of one or two right derivatives
of the literal external word, at the same positive comparison mass. -/
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
namespace ChargeLimit.Cross
open Minor (Cover)
variable {N : ℕ+} {X Y : Grassmann N} {b c d f ρ : ℝ}

structure Jet (ρ d : ℝ) (X : Grassmann N) (b : ℝ) : Prop where
  plain : Cover X b ρ
  first (p : Component N) : Cover (Paper.deriv p X) (d*b) ρ
  second (p q : Component N) : Cover (Paper.deriv q (Paper.deriv p X)) (d^2*b) ρ

namespace Jet

lemma start (N : ℕ+) (ρ : ℝ) : Jet ρ 0 (1 : Grassmann N) 1 := by
  refine ⟨Cover.one,fun p => ?_,fun p q => ?_⟩ <;>
    simp only [Paper.deriv_one,map_zero,zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0)] <;>
    exact Cover.zero

lemma zero (N : ℕ+) (ρ d : ℝ) : Jet ρ d (0 : Grassmann N) 0 := by
  refine ⟨Cover.zero,fun p => ?_,fun p q => ?_⟩ <;>
    simp only [map_zero,mul_zero] <;> exact Cover.zero

lemma scale (h : Jet ρ d X b) (z : ℂ) : Jet ρ d (z • X) (‖z‖ * b) := by
  refine ⟨h.plain.smul _,fun p => ?_,fun p q => ?_⟩
  · rw [map_smul,mul_left_comm]
    exact (h.first _).smul _
  rw [map_smul,map_smul,mul_left_comm]
  exact (h.second _ _).smul _

lemma sub (h : Jet ρ d X b) (k : Jet ρ d Y c) : Jet ρ d (X-Y) (b+c) := by
  refine ⟨h.plain.sub k.plain,fun p => ?_,fun p q => ?_⟩
  · rw [map_sub,mul_add]
    exact (h.first p).sub (k.first p)
  rw [map_sub,map_sub,mul_add]
  exact (h.second p q).sub (k.second p q)

lemma sum {ι : Type} [Fintype ι] {X : ι → Grassmann N} {b : ι → ℝ}
    (h : ∀ i, Jet ρ d (X i) (b i)) : Jet ρ d (∑ i, X i) (∑ i, b i) := by
  refine ⟨Cover.sum (fun i => (h i).plain),fun p => ?_,fun p q => ?_⟩
  · rw [map_sum,Finset.mul_sum]
    exact Cover.sum (fun i => (h i).first p)
  rw [map_sum,map_sum,Finset.mul_sum]
  exact Cover.sum (fun i => (h i).second p q)

lemma mono (h : Jet ρ d X b) (hb : 0 ≤ b) (hd : 0 ≤ d) (hf : d ≤ f) (hc : b ≤ c) :
    Jet ρ f X c := by
  have := hd.trans hf
  refine ⟨h.plain.mono hc,fun p => (h.first p).mono ?_,fun p q => (h.second p q).mono ?_⟩
  · gcongr
  gcongr

end Jet

end ChargeLimit.Cross
