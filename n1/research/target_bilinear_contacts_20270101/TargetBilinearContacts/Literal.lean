import TargetBilinearContacts.Physical

/-! The local scalar is independent of the recovering row and requires no choice of an inverse matrix. -/

namespace TargetBilinearContacts
open YM.CF Paper Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open YM.Lattice YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}
open TargetCenteredSusceptibility hiding price
open TargetMassCoefficients MeasureTheory
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
open DoubledMassNativeIntegrability
open scoped Real
variable {c : SU2 → ℝ}
open Matrix
open TargetOverlapRow
open TargetForceContacts

open DoubledMassNativeReparam TargetWardResponse
open DoubledMassJet
open scoped ComplexOrder
variable {Z : Matrix Paper.Field Paper.Field ℂ}
def literal (N : ℕ+) (a β : ℝ) (c : SU2 → ℝ) (hc : IsCutoff c)
    (g : Space → Space → ℂ) : ℂ :=
  (1/8 : ℂ) * ∑ x : Paper.Lattice N, ∑ y : Paper.Lattice N,
    g (position a x) (position a y) * read N β c hc (massSite x * massSite y)

theorem flip_order {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → ι → κ → κ → ℂ) :
    (∑ i, ∑ j, ∑ x, ∑ y, f i j x y) = ∑ x, ∑ y, ∑ i, ∑ j, f i j x y := by
  let F := fun (p : ι × ι) (q : κ × κ) => f p.1 p.2 q.1 q.2
  have e : (∑ p : ι × ι, ∑ q : κ × κ, F p q) = ∑ q, ∑ p, F p q := Finset.sum_comm
  simpa only [Fintype.sum_prod_type, F] using e

theorem literal_read (N : ℕ+) (a β : ℝ) (hc : IsCutoff c) (hz : Blocks Z)
    (g : Space → Space → ℂ) (r : Bool → ℂ)
    (hr : ∀ k, ∑ u, r u * Z (.bilinear u) (.bilinear k) = 1) :
    secondRead r (probe N a β c Z g) = (a:ℂ)^8 * literal N a β c hc g := by
  unfold secondRead literal
  rw [mul_left_comm ((a:ℂ)^8)]
  apply congrArg ((1/8:ℂ)*·)
  simp only [sites a hc hz,Finset.mul_sum]
  rw [flip_order]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [← site_read x y β hc r hr]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

theorem local_read (N : ℕ+) (a β : ℝ) (hc : IsCutoff c) (hz : Blocks Z)
    (g : Space → Space → ℂ) (r : Bool → ℂ)
    (hr : ∀ k, ∑ u, r u * Z (.bilinear u) (.bilinear k) = 1) :
    localRead N a β c Z g r = a^8 * (literal N a β c hc g).re := by
  rw [localRead, literal_read _ _ _ hc hz g r hr, ← Complex.ofReal_pow, Complex.re_ofReal_mul]

end
end TargetBilinearContacts

#print axioms TargetBilinearContacts.literal
#print axioms TargetBilinearContacts.flip_order
#print axioms TargetBilinearContacts.literal_read
#print axioms TargetBilinearContacts.local_read
