import ChargeLimit.ContactAnomaly
import ChargeLimit.ContactProduct

/-! One signed hierarchy extending the strict readings to all contact
configurations. Equivariance requires no restriction on the mixing
matrix. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Contact
variable {N : ℕ+}
open ChargeLimit.Finite

open Ordered MeasureTheory Filter
open scoped SchwartzMap

variable {k : ℕ} {c : SU2 → ℝ}

theorem rotate_word (M : MatrixZ) (U : GaugeField (N*2)) (w : Sites N) :
    rotateLiteral N (complete M U w) = complete (Finite.rotate M) U w := by
  rw [complete,rotate_average]
  exact congrArg _ ((quarter_acts U).word M w)

theorem complete_invariant (hw : IndexWindow N c) (β : ℝ) (M : MatrixZ) (w : Sites N) :
    expectation β c (fun U => complete (Finite.rotate M) U w) =
      expectation β c (fun U => complete M U w) := by
  simp_rw [← rotate_word]
  rw [expectation,expectation,integral_invariant hw]

theorem complete_zero (hw : IndexWindow N c) (β : ℝ) {M : MatrixZ}
    {l : Fin k → Paper.Field} (he : ∀ i, EigenRow M (l i))
    (hn : (∏ j, phase (l j)) ≠ 1) (x : Fin k → Lattice N) :
    expectation β c (fun U => complete M U (sites l x)) = 0 := by
  have h := complete_invariant hw β M (sites l x)
  have e (U : GaugeField (N*2)) : complete (Finite.rotate M) U (sites l x) =
      (∏ j, phase (l j)) • complete M U (sites l x) := by
    rw [complete,eigen_word he,map_smul]; rfl
  let z := ∏ j, phase (l j)
  have hv (F : GaugeField (N*2) → Grassmann N) :
      expectation β c (fun U => z • F U) = z * expectation β c F := by
    rw [expectation,expectation,← mul_div_assoc]
    congr 1
    unfold latticeIntegral
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    dsimp only
    rw [mul_smul_comm,map_smul,smul_eq_mul,mul_left_comm]
  simp_rw [e] at h
  rw [hv] at h
  exact (mul_eq_zero.mp ((sub_mul _ _ _).trans
    (by rw [one_mul,h,sub_self]))).resolve_left (sub_ne_zero.mpr hn)

def hierarchy (N : ℕ+) (a β : ℝ) (c : SU2 → ℝ) (M : MatrixZ)
    (l : Fin k → Paper.Field) (f : Points k → ℂ) :=
  ∑ x : Fin k → Lattice N, (a:ℂ)^(4*k) * f (fun j => position a (x j)) *
    expectation β c fun U => complete M U (sites l x)

theorem hierarchy_invariant (hw : IndexWindow N c) (a β : ℝ) (M : MatrixZ)
    (l : Fin k → Paper.Field) (f : Points k → ℂ) :
    hierarchy N a β c (Finite.rotate M) l f = hierarchy N a β c M l f := by
  simp only [hierarchy,complete_invariant hw]

theorem selection (hw : IndexWindow N c) (a β : ℝ) {M : MatrixZ}
    {l : Fin k → Paper.Field} (he : ∀ i, EigenRow M (l i))
    (hn : (∏ j, phase (l j)) ≠ 1) (f : Points k → ℂ) :
    hierarchy N a β c M l f = 0 := by
  simp only [hierarchy,complete_zero hw β he hn,mul_zero,Finset.sum_const_zero]

theorem away (a β : ℝ) (M : MatrixZ) (l : Fin k → Paper.Field) (f : Points k → ℂ)
    (hf : ∀ x : Fin k → Lattice N, f (fun j => position a (x j)) ≠ 0 → Function.Injective x) :
    hierarchy N a β c M l f = latticeCorrelation (N:=N) a β c M l f := by
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : f (fun j => position a (x j)) = 0
  · simp only [h,mul_zero,zero_mul]
  simp_rw [complete,average_disjoint _ _ _ (sites_nodup (hf x h) l),sites_literal]
  rfl

theorem ordered (N : ℕ+) (a β : ℝ) (M : MatrixZ) (l : Fin k → Paper.Field)
    {f : 𝓢(Points k,ℂ)} (hf : TimeOrdered f) :
    hierarchy N a β c M l f = latticeCorrelation (N:=N) a β c M l f :=
  away a β M l f (fun _ hx => ordered_injective hf hx)

end ChargeLimit.Contact
