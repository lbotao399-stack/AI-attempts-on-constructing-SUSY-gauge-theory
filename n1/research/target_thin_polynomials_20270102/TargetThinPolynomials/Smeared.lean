import TargetThinPolynomials.Live

/-! All slots simultaneously in the actual RawArray.value. The coefficients are summed only after the clearance check on the live tuples. -/

namespace TargetThinPolynomials
noncomputable section
open Paper Matrix MeasureTheory TargetReconstruction TargetGenerationWords TargetThinVolume
open scoped Matrix.Norms.L2Operator ComplexOrder SchwartzMap
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {X : RawArray p K Z} {m n : ℕ} {c : SU2 → ℝ} {β : ℝ}

open TargetThinGluino
open TargetThinNull TargetThinAnnihilator
variable {l : List (Sample X m n)} {w : Word X.R} {δ : ℝ} {t r : ℕ}
variable {d : X.R → ℕ} {b : X.R → ℝ} {B : ℝ}
def loadWord (X : RawArray p K Z) (m n : ℕ) (w : Word X.R) :=
  (w.map (totalWeight (weight X m n))).prod

theorem smeared (β' : ℕ → ℕ → ℝ) (hc : IsCutoff c)
    (hd : 0 < p m) (hs : Apart (p m) δ w)
    (hr : 0 < r) (hk : 2 * (p m / K m n) * ((t + t + r : ℕ) : ℝ) ≤ δ)
    (ha : ∀ e ∈ w, reaches X t e.1)
    (hp : ∀ e ∈ w, ∀ x, costs (d e.1) (b e.1) (X.Φ m n e.1 x))
    (hB : 0 ≤ B)
    (hv : ∀ P : List (Component (K m n)), P.length ≤ wordDegree d w + populationCap t w →
      centeredPrice (β' m n) c P ≤ B * ‖vacuum (K m n) (β' m n) c‖)
    (small : (populationCap t w:ℝ)^2 * penalty r ≤ 1) :
    ‖projected X c β' m n t w - X.value c β' m n w‖ ≤
      loadWord X m n w * price r (wordDegree d w) (populationCap t w) (wordCost b w) B := by
  have he := combined_price (β := β' m n) hc (weight X m n)
    (pieceAt X m n t) (atom X m n) (piece_tame t) atom_tame w
    (B := price r (wordDegree d w) (populationCap t w) (wordCost b w) B)
    (fun _ hl => sample_price hc hd hs hr hk ha hp hB hv small hl)
  rw [insert_eq] at he
  exact he

end
end TargetThinPolynomials

#print axioms TargetThinPolynomials.loadWord
#print axioms TargetThinPolynomials.smeared
