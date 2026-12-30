import ScalarCentering.Phases

namespace ScalarCentering
open Real

noncomputable def harmonic (X : Box) (γ : ℝ) (j : ℕ) (k : ℕ) (x : Point) : ℝ :=
  let a := X.a j
  let q := pace X.L (-γ) j
  let z := phase a x
  match k with
  | 0 => weights X γ j * wave a x
  | 1 => -(a ^ 2 * q * (2 * π)) * sin z
  | 2 => -(a * q * (2 * π)^2) * cos z
  | _ => (2 * π)^3 * q * sin z

theorem harmonic_next (X : Box) (γ : ℝ) (j k : ℕ) (hk : k < 3) (x : Point) (t : ℝ) :
    HasDerivAt (fun s => harmonic X γ j k (x + step 0 s))
      (harmonic X γ j (k+1) (x + step 0 t)) t := by
  have ha := (spacing X j).1
  have hs := (phase_slope (X.a j) x t).sin
  have hc := (phase_slope (X.a j) x t).cos
  interval_cases k
  · change HasDerivAt (fun s => weights X γ j * cos (phase (X.a j) (x + step 0 s)))
      (harmonic X γ j 1 (x + step 0 t)) t
    convert hc.const_mul (weights X γ j) using 1
    unfold harmonic weights
    dsimp
    field_simp
    ring
  · change HasDerivAt (fun s => -(X.a j ^ 2 * pace X.L (-γ) j * (2 * π)) *
      sin (phase (X.a j) (x + step 0 s))) (harmonic X γ j 2 (x + step 0 t)) t
    convert hs.const_mul (-(X.a j ^ 2 * pace X.L (-γ) j * (2 * π))) using 1
    unfold harmonic
    dsimp
    field_simp
    ring
  · change HasDerivAt (fun s => -(X.a j * pace X.L (-γ) j * (2 * π)^2) *
      cos (phase (X.a j) (x + step 0 s))) (harmonic X γ j 3 (x + step 0 t)) t
    convert hc.const_mul (-(X.a j * pace X.L (-γ) j * (2 * π)^2)) using 1
    unfold harmonic
    dsimp
    field_simp
    ring

theorem harmonic_period (X : Box) (γ : ℝ) (j k : ℕ) (hk : k ≤ 3) :
    OnTorus X.side (harmonic X γ j k) := by
  have hc : OnTorus X.side (fun x => cos (phase (X.a j) x)) := wave_box X j
  have hs : OnTorus X.side (fun x => sin (phase (X.a j) x)) := by
    rw [side_at X j]
    exact period_multiple (sine_period (spacing X j).1) (X.n j)
  intro x i
  have es : sin (phase (X.a j) (x + step i X.side)) = sin (phase (X.a j) x) := hs x i
  have ec : cos (phase (X.a j) (x + step i X.side)) = cos (phase (X.a j) x) := hc x i
  interval_cases k <;> simp [harmonic, es, ec, wave_box X j x i]

noncomputable def oscillatoryJet (X : Box) (N : ℕ) (γ : ℝ) :
    PureJet X.side 3 (modes X N (weights X γ)) 0 where
  J k x := ∑ j ∈ Finset.range N, harmonic X γ j k x
  start := rfl
  periodic k hk x i := Finset.sum_congr rfl fun j _ => harmonic_period X γ j k hk x i
  next k hk x t := HasDerivAt.sum fun j _ => harmonic_next X γ j k hk x t

end ScalarCentering

#print axioms ScalarCentering.harmonic_next
#print axioms ScalarCentering.harmonic_period
