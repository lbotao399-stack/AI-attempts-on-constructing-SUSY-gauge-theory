import XuGap.LineCharge

/-!
# Exact interpolation at a marked spin pair

The two slots of the marked pair are scaled by s. Restoring the
missing contact with weight 1 - s² gives an affine function of s²,
valid at zero too. No inverse of the input matrix is taken.
-/

noncomputable section
open Matrix Set
namespace XuGap

variable {n : ℕ} [NeZero n]

def scaledPair (p : MajoranaPairs n) (s : ℝ) (A : CBlock (FullSlot n)) :=
  (pairDiag (pairStretch p s))ᵀ * A * pairDiag (pairStretch p s)

theorem scaledPair_continuous (p : MajoranaPairs n) (A : CBlock (FullSlot n)) :
    Continuous (fun s => scaledPair p s A) :=
  ((pairStretch_continuous p).matrix_transpose.mul continuous_const).mul
    (pairStretch_continuous p)

theorem scaledPair_pf (p : MajoranaPairs n) (s : ℝ) (A : CBlock (FullSlot n)) :
    orientedPf (scaledPair p s A) = orientedPf A * (s:ℂ)^2 := by
  rw [scaledPair, orientedPf_congruence, pairStretch_det]

theorem scaledPair_difference (p : MajoranaPairs n) (s : ℝ) (A : CBlock (FullSlot n)) :
    orientedPf (scaledPair p s A + lineCharge p) - orientedPf (scaledPair p s A) =
      orientedPf (A + lineCharge p) - orientedPf A := by
  have hc := scaledPair_continuous p A
  have hd := (orientedPf_continuous.comp (hc.add (continuous_const (y := lineCharge p)))).sub
    (orientedPf_continuous.comp hc)
  have hall : s ∈ closure ({0}ᶜ : Set ℝ) := by
    rw [closure_compl_singleton]
    exact Set.mem_univ _
  refine closure_minimal ?_ (isClosed_eq hd continuous_const) hall
  intro t ht
  have hn : (t : ℂ)^2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht)
  have he : scaledPair p t (A + lineCharge p) =
      scaledPair p t A + (t^2 : ℝ) • lineCharge p := by
    rw [scaledPair, mul_add, add_mul, lineCharge_scale, scaledPair]
  have he' := scaledPair_pf p t (A + lineCharge p)
  rw [he, lineCharge_affine, Complex.ofReal_pow, scaledPair_pf] at he'
  change orientedPf (scaledPair p t A + lineCharge p) - orientedPf (scaledPair p t A) = _
  rw [scaledPair_pf]
  apply mul_left_cancel₀ hn
  linear_combination he'

theorem mark_pair_pf (p : MajoranaPairs n) (s : ℝ) (A : CBlock (FullSlot n)) :
    orientedPf (scaledPair p s A + (1-s^2 : ℝ) • lineCharge p) =
      (s : ℂ)^2 * orientedPf A +
        (1-(s : ℂ)^2) * orientedPf (scaledPair p 0 A + lineCharge p) := by
  have h := scaledPair_difference p 0 A
  rw [scaledPair_pf, Complex.ofReal_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at h
  rw [lineCharge_affine, scaledPair_difference, h, scaledPair_pf, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_pow]
  ring

end XuGap

#print axioms XuGap.scaledPair_continuous
#print axioms XuGap.scaledPair_pf
#print axioms XuGap.scaledPair_difference
#print axioms XuGap.mark_pair_pf
