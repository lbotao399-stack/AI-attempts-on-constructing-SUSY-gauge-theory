import ChargeCalibration.Stencil

namespace ChargeCalibration
open LatticeGap LatticeDag.Energy

noncomputable def traceReading {n : ℕ} [NeZero n] (F : Law n) (a β : ℝ) (t : Stencil) :=
  value F β (stressWord F a t) / plainValue n β

noncomputable def remainderReading {n : ℕ} [NeZero n] (F : Law n) (a β v : ℝ) (t : Stencil) :=
  value F β (residual F a v t) / plainValue n β

noncomputable def finiteRows (n : ℕ) [NeZero n] (a β v : ℝ) (t : Stencil) : ActionRows :=
  ⟨t.x, traceReading (lawA n) a β t, traceReading (lawP n) a β t, t.scalar,
    remainderReading (lawA n) a β v t, remainderReading (lawP n) a β v t⟩

theorem divide_word {n : ℕ} [NeZero n] (F : Law n) (a β v : ℝ) (t : Stencil) :
    -v * (value F β (bareWord F) / plainValue n β) =
      t.x * traceReading F a β t + (value F β 1 / plainValue n β) * t.scalar +
      remainderReading F a β v t := by
  rw [← mul_div_assoc, split_word]
  unfold traceReading remainderReading
  ring

noncomputable def measurements (fam : CouplingFamily) (δ : ℝ) (i N : ℕ) (t : Stencil) :=
  finiteRows ((fam.tr δ).size i N) ((fam.tr δ).a N) ((fam.tr δ).β i N)
    (speed fam δ i N) t

/-- Both equations follow from the actual lattice integrals. No
smallness or pointwise cancellation of the residual is used here. -/
theorem measure_both (fam : CouplingFamily) (δ : ℝ) (i N : ℕ) (t : Stencil) :
    Decomposition fam δ i N (measurements fam δ i N t) := by
  let tr := fam.tr δ
  let n := tr.size i N
  let a := tr.a N
  let β := tr.β i N
  let v := speed fam δ i N
  have ha := divide_word (lawA n) a β v t
  have hp := divide_word (lawP n) a β v t
  have hn : plainValue n β ≠ 0 := (positive_plain fam δ i N).ne'
  rw [bare_A, empty_A, div_self hn, one_mul] at ha
  rw [bare_P, empty_P] at hp
  exact ⟨ha, hp⟩

end ChargeCalibration

#print axioms ChargeCalibration.divide_word
#print axioms ChargeCalibration.measure_both
