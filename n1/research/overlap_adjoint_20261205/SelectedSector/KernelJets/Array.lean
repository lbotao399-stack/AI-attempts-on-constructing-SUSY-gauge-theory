import KernelJets.Fresh
import InteriorJets.Extension

/-! Leibniz on the complete ordered coefficient array. Keep one price for the scalar multiplier and sum the operator norms over the original outputs. -/
namespace XuGap.KernelJets
noncomputable section
open scoped BigOperators

open WickJets Matrix
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {D B : ℝ}
open Filter Topology MeasureTheory MagneticGrid
open scoped ENNReal
variable {ι : Type} [Fintype ι] {chart : Set (ι → ℝ)}
open Guarded InteriorJets GroupedPaths
variable {T J χ Seed Out : Type} [Fintype χ] [Fintype Out]
    (coord : J × χ ↪ ι) (blocked : Seed → Finset T) {n : ℕ} (g : Fin n → Record T J)
    {R d₁ L H G P : ℝ} (pr : 0 < R) (lo : 1 < d₁) (hi : d₁ < 2)
    (hl : 0 ≤ L) (hh : 1 ≤ H) (loss : controls χ K d₁ H) (hg : 0 ≤ G) (hp : 0 ≤ P)
    {target : Out → chart → ℂ} (ext : Extension K u R L G P target)
    {W : chart → ℝ} {F : chart → E → ℂ} (q : Variation K u D W F)

theorem array_product {w : E} {F : E → ℂ} (s : priced K w D B F)
    (f : Out → E → ℂ) (df : ∀ y, ContDiff ℝ K (f y))
    (bd : ∀ k, k ≤ K → ∑ y, ‖iteratedFDeriv ℝ k (f y) w‖ ≤ G^k*P)
    (k : ℕ) (hk : k ≤ K) :
    (∑ y, ‖iteratedFDeriv ℝ k (fun a => F a * f y a) w‖) ≤
      (D + G)^k * (B*P) := by
  have hn : (k : WithTop ℕ∞) ≤ K := by exact_mod_cast hk
  refine (Finset.sum_le_sum fun y _ => norm_iteratedFDeriv_mul_le s.1 (df y) w hn).trans ?_
  rw [Finset.sum_comm,add_pow,Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← Finset.mul_sum]
  have a := s.2 i ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hk)
  have b := bd (k-i) ((Nat.sub_le _ _).trans hk)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (k.choose i))) b
    (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans a))).trans_eq (by ring)

def whole (ext : Extension K u R L G P target) (F : chart → E → ℂ) (y : Out)
    (z : chart) (w : E) : ℂ := F z w * ext.value y z w

include q in
theorem smooth_whole (y : Out) (z : chart) : ContDiff ℝ K (whole ext F y z) :=
  (q.atCenter z).1.mul (ext.smoothValue y z)

include q in
theorem measured_whole (y : Out) (w : E) : Measurable (fun z => whole ext F y z w) :=
  (q.measured w).mul (ext.measuredValue y w)

def branch (ext : Extension K u R L G P target) (F : chart → E → ℂ)
    (d₁ : ℝ) (p : picks g) (y : Out) (z : chart) : E → ℂ :=
  split coord blocked g R d₁ (ext.argument z) (whole ext F y z) p

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.array_product
#print axioms XuGap.KernelJets.whole
#print axioms XuGap.KernelJets.smooth_whole
#print axioms XuGap.KernelJets.measured_whole
#print axioms XuGap.KernelJets.branch
