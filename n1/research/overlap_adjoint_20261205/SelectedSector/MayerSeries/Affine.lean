import MayerSeries.Restricted

/-! Recombine the unordered series on the active coordinates with the affine constant of (11.2). -/
namespace XuGap.MayerSeries
noncomputable section
open scoped BigOperators

open Step17Source.Occupied.Marked ActualPhysicalWindowResidual851
open Matrix MeasureTheory Sprint19 ActualSelectedGramWindowBinding851
open ActiveLaw (active translate exponent squares Integrated)
open WindowLog (mean energy)
open scoped ENNReal
variable {G I R : Type} [Fintype G] [DecidableEq G] [Fintype R]
  (W : Windows I G) (Y : Rows G R) (O : NativeWindowRoster G) {g K : ℝ}

def factor (W : Windows I G) (Y : Rows G R) (O : NativeWindowRoster G) (g : ℝ)
    (t : Finset (RatioLabel G W.active)) (z : W.active → ℝ) : ℂ :=
  let A := fullSelectedGram W Y
  let j := fullSelectedSource W Y
  let w := mean A O j
  Real.exp (-energy W Y w / g^2) • term A O j (((g^2)⁻¹ : ℝ) : ℂ) g
    (Function.Embedding.subtype (· ∈ W.active)) t z

def Active (W : Windows I G) (Y : Rows G R) (O : NativeWindowRoster G) (g K : ℝ) : Prop :=
  All (fullSelectedGram W Y) O (fullSelectedSource W Y) (((g^2)⁻¹ : ℝ) : ℂ) g
    (Function.Embedding.subtype (· ∈ W.active)) K

theorem affine (a : Active W Y O g K) (hg : 0 < g) (z : W.active → ℝ) :
    let A := fullSelectedGram W Y
    let C := actualSymCovariance A O
    let w := mean A O (fullSelectedSource W Y)
    HasSum (fun t => factor W Y O g t z) ((Real.exp (exponent W Y C w g z) : ℝ) : ℂ) := by
  unfold Active at a
  have eq := layers (exponents a z)
  have v := all_agree a z
  rw [eq] at v
  dsimp only
  rw [Complex.ofReal_exp,RatioWords.exponent_eq W Y O hg z,Complex.exp_add,← Complex.ofReal_exp]
  exact v.mul_left _

end
end XuGap.MayerSeries
#print axioms XuGap.MayerSeries.factor
#print axioms XuGap.MayerSeries.Active
#print axioms XuGap.MayerSeries.affine
