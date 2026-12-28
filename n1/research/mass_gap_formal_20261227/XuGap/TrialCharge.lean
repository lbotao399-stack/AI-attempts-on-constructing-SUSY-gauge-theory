import XuGap.PairCharge

/-!
# Exact product rule on a fixed external energy interval

The charge at the external cutoff suffices at every stage of
the limit even though the intermediate bands grow without bound.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} {e : GapScale} {Q R : ℝ → H →L[ℂ] H}
    {D F : ℝ → H →L[ℂ] H} {p q : Bool}

variable (a : BandFamily S Q) {b d : ℝ}

def pairTrial (S : JointSpectrum H) (e : GapScale)
    (D F : ℝ → H →L[ℂ] H) (b : ℝ) (k : ℕ) :=
  compressed (S.cut (b*e)) (lowSequence S e D F ⌊b⌋₊ k)

def PairSeries (S : JointSpectrum H) (e : GapScale) (D F : ℝ → H →L[ℂ] H) : Prop :=
  ∀ b : ℝ, 0 < b → Tendsto (pairTrial S e D F b) atTop (𝓝 (pairSlice S e D F b))

include a in
theorem BandFamily.sandwich (hb : 0 < b) (hd : b ≤ d) (p : Bool) (A : H →L[ℂ] H) :
    bandAct (Q b) p (compressed (S.cut b) A) =
      compressed (S.cut b) (bandAct (Q d) p A) :=
  bandAct_sides ((a.right hb le_rfl).trans (a.left hb hd).symm)
    ((a.left hb le_rfl).trans (a.right hb hd).symm) p A

variable [CompleteSpace H]

include a in
theorem BandFamily.trial (e : GapScale) (p q : Bool) (hb : 0 < b) (k : ℕ) :
    bandAct (Q (b*e)) (p ^^ q) (pairTrial S e D F b k) =
      pairTrial S e (chargedSlice e Q p D) F b k +
        (if p then -pairTrial S e D (chargedSlice e Q q F) b k
          else pairTrial S e D (chargedSlice e Q q F) b k) := by
  let n := ⌊b⌋₊ + 1
  let K := (2:ℝ)^(k+firstShell n)
  let r : ℝ := (1+↑(n+lowReach n K:ℕ))*e
  have h := a.low (D := D) (F := F) e p q n K (le_max_right (b*e) r)
  simp only [pairTrial,lowSequence]
  rw [a.sandwich (mul_pos hb e.property.1) (le_max_left _ r),h]
  cases p <;> simp only [K,n,compressed,mul_add,add_mul,if_true,if_false,
    Bool.false_eq_true,mul_neg,neg_mul]

include a in
theorem BandFamily.product (h : PairSeries S e D F)
    (hl : PairSeries S e (chargedSlice e Q p D) F)
    (hr : PairSeries S e D (chargedSlice e Q q F)) (hb : 0 < b) :
    chargedSlice e Q (p ^^ q) (pairSlice S e D F) b =
      pairSlice S e (chargedSlice e Q p D) F b +
        (if p then -pairSlice S e D (chargedSlice e Q q F) b
          else pairSlice S e D (chargedSlice e Q q F) b) := by
  have t := ((bandAct (Q (b*e)) (p ^^ q)).continuous.tendsto _).comp (h b hb)
  have u := t.congr' (Eventually.of_forall fun k =>
    a.trial (D := D) (F := F) e p q hb k)
  cases p
  · exact tendsto_nhds_unique u ((hl b hb).add (hr b hb))
  · exact tendsto_nhds_unique u ((hl b hb).add (hr b hb).neg)

#print axioms XuGap.BandFamily.sandwich
#print axioms XuGap.BandFamily.trial
#print axioms XuGap.BandFamily.product

end XuGap
