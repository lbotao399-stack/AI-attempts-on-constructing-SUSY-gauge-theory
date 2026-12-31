import ChargeLimit.CurrentReflection
import ChargeLimit.CurrentBalance
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Taking the time-odd part preserves the size estimate and
the order-n jet with no loss in the constants. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace ChargeLimit.VacuumSign
variable {s t h L M : ℝ} {n m : ℕ} {f g : ℝ → ℝ}
variable {N : ℕ} {R B C D J : ℝ}
variable {χ ζ : Profile} {j : Current} {H : ℝ → ℝ}
variable {a b c e Φ : ℝ} {P : ℝ → ℝ}
variable {φ ψ : Profile} {g₄ : Current}

lemma odd_jet (hd : ContDiff ℝ n f)
    (hb : ∀ u ∈ Icc (-(n:ℝ)) n, |iteratedDeriv n f u| ≤ D) :
    Jet n (fun r => (f r - f (-r))/2) (Icc 0 n) D := by
  let l : ℝ → ℝ := fun r => f (-r)
  have hl : ContDiff ℝ n l := hd.comp contDiff_neg
  have hu := (hd.sub hl).div_const 2
  constructor
  · intro k hk u _
    exact hu.differentiable_iteratedDeriv k (by exact_mod_cast hk) u
  · intro u hx
    change |iteratedDeriv n (fun r => (f-l) r / 2) u| ≤ D
    rw [iteratedDeriv_div_const (f-l),iteratedDeriv_sub hd.contDiffAt hl.contDiffAt]
    have hw : (0:ℝ) ≤ n := by positivity
    have hp := hb u ⟨by linarith [hx.1],hx.2⟩
    have hm := hb (-u) ⟨by linarith [hx.2],by linarith [hx.1]⟩
    have hj : |iteratedDeriv n l u| ≤ D := by
      unfold l
      rw [iteratedDeriv_comp_neg,smul_eq_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      exact hm
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [abs_sub (iteratedDeriv n f u) (iteratedDeriv n l u),hp,hj]

/-- Smoothness at spatial separation, with just one uniform derivative bound. -/
structure Regular (n : ℕ) (g₄ : Current) (D : ℝ) : Prop where
  cost : 0 ≤ D
  smooth : ∀ z, 1/2 ≤ ‖z‖ → ContDiff ℝ n (fun r => g₄ r z)
  bound : ∀ z, 1/2 ≤ ‖z‖ → ∀ u ∈ Icc (-(n:ℝ)) n,
    |iteratedDeriv n (fun r => g₄ r z) u| ≤ D

namespace Inversion
variable (d : Inversion g₄)
include d

lemma growth (h : Growth g₄ C) : Growth (oddTime g₄) C := by
  refine ⟨h.cost,fun t ht z => ?_⟩
  have hm := h.bound t ht (-z)
  rw [norm_neg] at hm
  rw [d.rep ht,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [abs_add_le (g₄ t z) (g₄ t (-z)),h.bound t ht z,hm]

lemma outer (h : Regular n g₄ D) : Outer n (oddTime g₄) D :=
  ⟨h.cost,odd_start g₄,fun _ ht => d.symmetric.slice ht,
    fun z hz => odd_jet (h.smooth z hz) (h.bound z hz)⟩

lemma odd_integral (he : ∀ z, ζ (-z) = ζ z) (h : Local ζ) (ht : 0 < t) :
    read ζ (oddTime g₄) t = read ζ g₄ t := by
  rw [← d.reflected he h.cont h.compact ht,d.mirror he ht,neg_neg]

end Inversion
end ChargeLimit.VacuumSign
