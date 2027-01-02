import InteriorJets.AllPicks
import InteriorJets.Pair
import Guarded.DerivativeSupport
import InteriorJets.Evaluation

/-! Use the real held-coordinate map in every profile of one ordered reading. No chart is translated in the integration variable. -/
namespace XuGap.InteriorJets
noncomputable section
open scoped BigOperators

open Guarded
open scoped ContDiff
variable {ι χ J T Seed E : Type} [Fintype ι] [Fintype χ] (coord : J × χ ↪ ι)
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K n : ℕ}
    (blocked : Seed → Finset T) (g : Fin n → Record T J)
    {R d : ℝ} (pr : 0 < R) (lo : 1 < d) (hi : d < 2)
    (Z : E → ι → ℝ) (x : E) (dz : ContDiff ℝ K Z)

def split (R d : ℝ) (Z : E → ι → ℝ) (f : E → ℂ) (p : picks g) (x : E) :=
  part blocked g (fun j u => radial coord (2*R) (8*R) j (Z u))
    (fun j u => radial coord R (d*R) j (Z u)) x (f x) p

include dz in
theorem radial_map (a b : ℝ) (j : J) :
    ContDiff ℝ K (fun u => radial coord a b j (Z u)) :=
  ((radial_smooth (A := a) (B := b) coord j).of_le
    (WithTop.coe_le_coe.mpr (show (K:ℕ∞) ≤ ⊤ from le_top))).comp dz

include dz in
theorem split_smooth (f : E → ℂ) (df : ContDiff ℝ K f) (p : picks g) :
    ContDiff ℝ K (split coord blocked g R d Z f p) :=
  (weight_smooth blocked g _ _ (radial_map coord Z dz (2*R) (8*R))
    (radial_map coord Z dz R (d*R)) p).smul df

include dz pr lo in
theorem only_large [DecidableEq J] (f : E → ℂ) (p : picks g) {i : ℕ} (v : Fin i → E)
    (nz : iteratedFDeriv ℝ i (split coord blocked g R d Z f p) x v ≠ 0) :
    ∀ j ∈ edges g p, large coord R (Z x) j := by
  have lt := (one_mul R).symm.trans_lt (mul_lt_mul_of_pos_right lo pr)
  apply derivative_support coord blocked g p Z x dz.continuous.continuousAt pr lt
    (fun j u => radial coord (2*R) (8*R) j (Z u)) f i
  intro he
  have h : iteratedFDeriv ℝ i (split coord blocked g R d Z f p) x = 0 := he
  exact nz (by rw [h]; rfl)

end
end XuGap.InteriorJets
#print axioms XuGap.InteriorJets.split
#print axioms XuGap.InteriorJets.radial_map
#print axioms XuGap.InteriorJets.split_smooth
#print axioms XuGap.InteriorJets.only_large
