import D4Bridge.MinorityLimit
import ScatterWindow

/-! Two row sums on a common window detect the separated reading up to the sharp factor two. The denominator never appears in the finite identity. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open XuGap.MagneticGrid
open Finset
variable {I : Type*} [Fintype I] {W : I → I → ℝ} {f g : I → ℝ}

/-- Sum only the first endpoint after forming the same window on the second one. -/
def profileRow (W : I → I → ℝ) (u h : I → ℝ) :=
  ∑ i, u i * ∑ j, h j * W i j

theorem profile_row_eq (W : I → I → ℝ) (u h : I → ℝ) :
    profileRow W u h = siteForm W u h := by
  simp only [profileRow,siteForm,mul_sum,mul_assoc]

theorem profile_row_add (s : PairSign W) (u f g : I → ℝ) :
    profileRow W u (f+g) = siteForm W u f + siteForm W u g := by
  rw [profile_row_eq, form_sym s.sym u, form_sym s.sym u f, form_sym s.sym u g]
  simpa [Pi.add_def] using form_comb W 1 1 f g u

theorem marginal_rows (s : PairSign W) (hf : 0 ≤ f) (hg : 0 ≤ g) :
    let L := profileRow W f (f+g)
    let R := profileRow W g (f+g)
    let X := siteForm W f g
    X ≤ min L R ∧ min L R ≤ 2*X ∧ L*R ≤ X*(L+R) := by
  dsimp only
  rw [profile_row_add s, profile_row_add s, form_sym s.sym g f, add_comm (siteForm W f g)]
  exact minority_control (form_nonneg s.pos hf hf) (form_nonneg s.pos hg hg)
    (form_nonneg s.pos hf hg) (by rw [mul_comm]; exact crossed_covariance s hg f)

#print axioms XuGap.NativeSchwartz.profileRow
#print axioms XuGap.NativeSchwartz.profile_row_eq
#print axioms XuGap.NativeSchwartz.profile_row_add
#print axioms XuGap.NativeSchwartz.marginal_rows
end XuGap.NativeSchwartz
