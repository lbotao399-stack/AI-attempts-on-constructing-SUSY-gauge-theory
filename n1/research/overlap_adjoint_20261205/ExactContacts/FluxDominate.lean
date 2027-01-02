import ExactContacts.FluxConvolution
import ExactContacts.FluxSpread

/-! # Pointwise domination of any separated complex source before Haar integration -/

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

open scoped ComplexOrder

variable {Q : Programme} (X : Auxiliary Q) (i N : ℕ) {f g : GoT.Test}

theorem edge_abs (b : Geometry) (β : ℝ) (x y : Site b.n) (A : Config b.n) :
    ‖edgeDensity β x y A‖ = (edgeDensity β x y A).re := by
  obtain ⟨p,h⟩ := Complex.nonneg_iff.mp (edge_density_nonneg b β x y A)
  have e : edgeDensity β x y A = ((edgeDensity β x y A).re : ℂ) := Complex.ext rfl h.symm
  conv_lhs => rw [e,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p]

theorem separated_abs (s : SepP X.d [f,g]) {r : ℝ}
    (q : ∀ z ∈ tsupport f ×ˢ tsupport g, r ≤ separation X.d z) (A : Config (X.size N)) :
    ‖Marked.density X i N f g A‖ ≤
      256 * (SchwartzMap.seminorm ℂ 0 0 f * SchwartzMap.seminorm ℂ 0 0 g) *
        tailDensity (Q.tr.β i N) r A := by
  let e := sheets (X.size N)
  let B := SchwartzMap.seminorm ℂ 0 0 f * SchwartzMap.seminorm ℂ 0 0 g
  let E := fun x y => edgeDensity (Q.tr.β i N) x y A
  have b : 0 ≤ B := mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
  rw [edgeExpansion i N s,← e.sum_comp]
  simp only [← e.sum_comp (fun y => _), Fintype.sum_prod_type (α₁:=Site (X.size N)) (α₂:=Sheet)]
  unfold tailDensity
  simp only [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [Finset.sum_comm]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  have d (a c : Sheet) :
      ‖f (X.pos N (copySite x a)) * g (X.pos N (copySite y c)) * E x y‖ ≤
        B * (if r ≤ radius x y then (E x y).re else 0) := by
    have j : 0 ≤ (E x y).re :=
      (Complex.nonneg_iff.mp (edge_density_nonneg (X.lattice N) _ _ _ A)).1
    have k : 0 ≤ B * (if r ≤ radius x y then (E x y).re else 0) :=
      mul_nonneg b (ite_nonneg j le_rfl)
    by_cases u : f (X.pos N (copySite x a)) = 0
    · simpa only [u,zero_mul,norm_zero] using k
    by_cases v : g (X.pos N (copySite y c)) = 0
    · simpa only [v,mul_zero,zero_mul,norm_zero] using k
    have m := (q _ (Set.mk_mem_prod (subset_tsupport f u) (subset_tsupport g v))).trans_eq
      (radius_eq X N x y a c)
    rw [if_pos m,norm_mul,norm_mul]
    refine mul_le_mul (mul_le_mul (SchwartzMap.norm_le_seminorm ℂ _ _)
      (SchwartzMap.norm_le_seminorm ℂ _ _) (norm_nonneg _) (apply_nonneg _ _))
      (edge_abs (X.lattice N) _ _ _ _).le (norm_nonneg _) b
  have a (x : Site (X.size N)) (s : Sheet) : e (x,s) = copySite x s := rfl
  simp only [a,fold_copy]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => d a c)).trans ?_)
  simp only [Finset.sum_const,Finset.card_univ,Sheet,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,nsmul_eq_mul,B,E]
  norm_num
  exact le_of_eq (by ring)

end ExactContacts.FluxShift
