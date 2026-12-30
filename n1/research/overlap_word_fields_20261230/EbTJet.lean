import EbTSide

/-! Iteration with a fixed positive width, followed by the subdivision
which restores total damping to the prescribed slab width. -/
noncomputable section
open Filter Topology Set
open scoped NNReal
open GoT GoT.Theory FieldReconstruction ChiralValues WordEstimate OsReflection
open WordShift SlabTransfer SlabCoefficients SlabDensity
namespace SlabTrace
variable {T : Theory} {I : Type} {B : T.U.BorelCalculus}
variable {E : I → T.U.smooth} {C : ℝ≥0 → I → I}

def duration (s : ℝ≥0) (m : ℕ) : ℝ≥0 := ((m : ℝ≥0) + 1) * s

theorem duration_succ (s : ℝ≥0) (m : ℕ) : duration s (m+1) = s + duration s m := by
  simp only [duration,Nat.cast_add,Nat.cast_one]
  ring

theorem duration_split (s : ℝ≥0) (m : ℕ) : duration (SlabDensity.split s m) m = s := by
  rw [duration,SlabDensity.split,mul_div_cancel₀]
  positivity

theorem fixed (g : ShiftedWords B C E) (r : Retreat C) {s : ℝ≥0} (u : 0 < s)
    {h : ℕ → ℝ≥0} (d : ∀ n, 0 < h n) (p : Tendsto (fun n => (h n : ℝ)) atTop (𝓝 0))
    (m : ℕ) (x : I →₀ ℂ) :
    Tendsto (fun n => (WordEstimate.read E (side C s (h n) m x) : T.H))
      atTop (𝓝 (jet B (duration s m) m (WordEstimate.read E x))) := by
  induction m with
  | zero =>
    simp only [side,pow_zero,mul_one,shift_read g u,jet,Module.End.one_apply,
      duration,Nat.cast_zero,zero_add,one_mul]
    exact tendsto_const_nhds
  | succ m ih =>
    have e : 0 < (duration s m : ℝ) := by
      change 0 < duration s m
      unfold duration
      positivity
    let v := ((T.U.P 0)^m) (WordEstimate.read E x)
    have z := moving B u d p (v := warm B e v) ih
    simp only [side_succ r,quotient_read g u (d _)]
    rw [jet,duration_succ,NNReal.coe_add,pow_succ',Module.End.mul_apply]
    erw [(heat_semigroup B).2.2 _ _ s.property e.le,ContinuousLinearMap.mul_apply]
    rw [heat_momentum] at z
    exact z

theorem jet_limit : SideClaim := by
  intro T B I C E g r s u h d p m x
  have j : 0 < SlabDensity.split s m := by unfold SlabDensity.split; positivity
  have z := fixed g r j d p m x
  rw [duration_split] at z
  exact z

#print axioms SlabTrace.duration
#print axioms SlabTrace.duration_succ
#print axioms SlabTrace.duration_split
#print axioms SlabTrace.fixed
#print axioms SlabTrace.jet_limit
end SlabTrace
