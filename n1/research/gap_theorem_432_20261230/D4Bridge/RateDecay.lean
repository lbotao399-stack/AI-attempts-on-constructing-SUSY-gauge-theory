import D4Bridge.DiamondOrbit
import D4Bridge.LocalOrbit
import D4Bridge.RateAverage
import D4Bridge.RawDecay
import D4Bridge.SquarePair

/-! The arbitrary real exponent is fixed before the ultrafilter.
One square order controls both rows, on the original smooth domain. -/

noncomputable section

open MeasureTheory Filter Topology Set Metric

open scoped SchwartzMap InnerProductSpace FourierTransform

namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}

    {ι L : Type*} [Group L] [TopologicalSpace L]
    (X : ContinuumSector S L ι) (a : ι) (e : ℕ → ℝ) (d : ℝ)

theorem rate_decay (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (he : ∀ i, 0 < e i) (hu : ∀ i, e i ≤ 1) (hz : Tendsto e atTop (𝓝 0))
    (w : WardLocality X.fields) {B : ℝ} {p n : ℕ} (hp : d ≤ p)
    (hB : FieldGrowth (originOp (X.fields.form a)) d B n) (hv : RateVacuum X a d)
    (hs : SquareOrder S e (rateArray S e (X.fields.form a) d) U) :
    Tendsto (fun i => ‖originOp (X.fields.form a) (e i)‖ / (e i)^d)
      (U : Filter ℕ) (𝓝 0) := by
  let D := rateArray S e (X.fields.form a) d
  have hD := rate_raw S e (X.fields.form a) d he hu hp hB
  have hMass : (∫ x,(actualPositiveWeight x).re) = 1 := by
    change (∫ x, Complex.reCLM (actualPositiveWeight x)) = 1
    rw [Complex.reCLM.integral_comp_comm actualPositiveWeight.integrable,actualPositiveWeight_mass]
    simp
  have hfun : (fun i => ‖originOp (X.fields.form a) (e i)‖ / (e i)^d) =
      (fun i => ‖D 1 1 i‖) := by
    funext i
    rw [show D = rateArray S e (X.fields.form a) d from rfl,rate_square,
      _root_.norm_smul (↑((e i)^(-d)) : ℂ) (originOp (X.fields.form a) (e i)),
      Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg (he i).le _),
      Real.rpow_neg (he i).le,inv_mul_eq_div]
  rw [hfun]
  refine raw_decay S e D he U _ _ (actualNativeD3_contract X U e he).1
    ((actualNativeSuperalgebra_generators X e he U 0).cutoff) seed_bound unitSeed
    (fun x => (actualPositiveWeight x).re) actualPositiveWeight_nonneg
    (Complex.continuous_re.comp actualPositiveWeight.continuous)
    (Complex.reCLM.integrable_comp actualPositiveWeight.integrable)
    actualPositiveWeight_zero hMass hD ?_
  intro f η hη hη' hf
  let T := fun i => X.fields.smear a (rateTest (he i) d f)
  have hF := rate_identifies X a e d he hf
  refine ⟨fun i => (T i).act,fun i => (T i).back,fun i => (T i).formal,hF,?_⟩
  let R := realizedPair S e D f (fun i => (T i).act) he hD
    (fun i => (T i).back) (fun i => (T i).formal) hF
  have h₁ : LocalTest 1 f := fun x hx => lt_of_lt_of_le (hf hx) hη'
  have reg := square_pair S e D he hD U hs f h₁ (fun i => (T i).act)
    (fun i => (T i).back) (fun i => (T i).formal) hF
  have hdia := diamond_pair X a e he R d hf (fun _ => rfl) (fun _ => rfl)
  exact ⟨rate_average X a e d U hU he hu hz w hp hB hv hη hη' hf R rfl,
    diamond_orbit X a e U he R w hdia hη reg unitSeed⟩

end XuGap.NativeSchwartz
