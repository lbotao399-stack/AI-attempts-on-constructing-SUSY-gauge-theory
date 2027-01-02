import ExactContacts.FluxTests

/-! # Every separated physical pair as a sum over a single displacement -/

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open MeasureTheory Filter Topology
open LatticeGap LatticeGap.Xi LatticeMove LatticeDag.Exchange
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.NativePTransitions947 XuGap.NativePTransitionCocycle947
open XuGap.NativePSU2947 XuGap.MagneticGrid
open XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open ExactContacts.Marked ExactContacts.Curvature
namespace ExactContacts.FluxShift

variable {n : ℕ} [NeZero n]

variable {P : Programme} (X : Auxiliary P) (i N : ℕ)
variable {f g : GoT.Test}

def periodize (f : GoT.Test) (x : Site (X.size N)) : ℂ :=
  ∑ s : Sheet, f (X.pos N (copySite x s))

theorem period_pair (h : 2*X.d ≤ P.tr.side i) (s : SepP X.d [f,g]) :
    X.pair i N f g = ∑ x, ∑ y,
      periodize X N f x * periodize X N g y * (Marked.siteWeight X i N x y : ℂ) := by
  rw [pair_atoms N (aligned_pair X h) s]
  let e := sheets (X.size N)
  rw [← (Equiv.prodCongr e e).sum_comp,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type (α₁:=Site (X.size N)) (α₂:=Sheet)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [periodize,Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  change f (X.pos N (copySite x a)) * g (X.pos N (copySite y b)) *
    (atom X i N (copySite x a,copySite y b) : ℂ) = _
  simp only [atom,fold_copy,Marked.siteWeight]

theorem site_add (x z : Site (X.size N)) :
    Marked.siteWeight X i N x (z+x) = Marked.siteWeight X i N 0 z := by
  have u := edge_add (X.lattice N).even (P.tr.β i N) 0 z x
  rw [zero_add] at u
  rw [Marked.siteWeight,Marked.siteWeight,u]

theorem convolution (h : 2*X.d ≤ P.tr.side i) (s : SepP X.d [f,g]) :
    X.pair i N f g = ∑ z, (∑ x, periodize X N f x * periodize X N g (z+x)) *
      (Marked.siteWeight X i N 0 z : ℂ) := by
  rw [period_pair X i N h s]
  simp only [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight x)]
  exact Finset.sum_congr rfl fun z _ => by rw [Equiv.coe_addRight,site_add]

end ExactContacts.FluxShift
