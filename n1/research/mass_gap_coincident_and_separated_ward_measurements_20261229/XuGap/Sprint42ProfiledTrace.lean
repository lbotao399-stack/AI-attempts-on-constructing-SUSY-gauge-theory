import XuGap.Sprint42TraceKernel
import XuGap.Sprint42OverlapWard

/-!
The profile on the X slot of the kinetic row cannot be moved past D.
This module also serves as the joint import of the finite and completed
calculations. All sums are on one fixed history as in TraceKernel.
-/
noncomputable section
namespace XuGap.Sprint42.Deletion
open scoped Matrix
variable {k ι : Type*} [CommRing k] [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι k

def marked (C : M) (g : ι → k) : M := Matrix.of fun s i => g s * C s i

def exchange (D : M) (g f : ι → k) (a : ι) : k :=
  (D *ᵥ fun s => g s * f s) a - g a * (D *ᵥ f) a

omit [DecidableEq ι] in
theorem exchange_kernel (D : M) (g f : ι → k) (a : ι) :
    exchange D g f a = ∑ s, D a s * (g s - g a) * f s := by
  simp only [exchange, Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem marked_single (C D K : M) (h : C*K = 1-Dᵀ) (g f : ι → k) (a : ι) :
    single (marked C g) K f a =
      g a * (f a - (D *ᵥ f) a) - exchange D g f a := by
  have hmove : single (marked C g) K f a = single C K (fun s => g s * f s) a := by
    unfold single
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro i _
    change g s * C s i * (K i a * f s) = C s i * (K i a * (g s * f s))
    ring
  rw [hmove, single_exact C D K h]
  unfold exchange
  ring

def exchangeFour (D : M) (g : ι → k) (F : ι → ι → ι → ι → k) (a b c d : ι) : k :=
  exchange D g (fun s => F s b c d) a - exchange D g (fun s => F s a c d) b +
  exchange D g (fun s => F s a b d) c - exchange D g (fun s => F s a b c) d

/-- A profile is constant across the two letters at each mass site.
Here the only charge consequences needed are P a b = P c d = 0. -/
theorem profiled_trace (C D K : M) (h : C*K = 1-Dᵀ)
    (skew : ∀ i j, K j i = -K i j)
    (P : ι → ι → k) (F : ι → ι → ι → ι → k)
    (law : ∀ i a b c, (D *ᵥ fun s => F s a b c) i = front K P i a b c)
    (a b c d : ι) (hb : F b a c d = -F a b c d)
    (hc : F c a b d = F a b c d) (hd : F d a b c = -F a b c d)
    (ab : P a b = 0) (cd : P c d = 0)
    (g : ι → k) (gb : g b = g a) (gd : g d = g c) :
    inserted (marked C g) K F a b c d - self (marked C g) K * F a b c d =
      (g a + g c) * (2 * F a b c d + cross K P a b c d) -
        exchangeFour D g F a b c d := by
  let T := marked C g
  have expansion : inserted T K F a b c d =
      self T K * F a b c d + single T K (fun s => F s b c d) a -
      single T K (fun s => F s a c d) b + single T K (fun s => F s a b d) c -
      single T K (fun s => F s a b c) d := by
    simp only [inserted, self, single, mul_sub, mul_add, mul_neg, neg_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      Finset.sum_mul, mul_assoc]
  change inserted T K F a b c d - self T K * F a b c d = _
  rw [expansion]
  simp only [T, marked_single C D K h, law, hb, hc, hd, gb, gd, front, cross, ab, cd,
    exchangeFour]
  rw [skew a c, skew b c, skew a d, skew b d]
  ring

omit [DecidableEq ι] in
/-- A relative mixed test vanishes when the row site coincides with
either mass site. Only the exchange integral remains in the raw insertion. -/
theorem mixed_raw (D : M) (g : ι → k) (F : ι → ι → ι → ι → k)
    (a b c d : ι) (ga : g a = 0) (gb : g b = 0) (gc : g c = 0) (gd : g d = 0) :
    -exchangeFour D g F a b c d =
      -(D *ᵥ fun s => g s * F s b c d) a +
        (D *ᵥ fun s => g s * F s a c d) b -
        (D *ᵥ fun s => g s * F s a b d) c +
        (D *ᵥ fun s => g s * F s a b c) d := by
  unfold exchangeFour exchange
  rw [ga, gb, gc, gd]
  ring

end XuGap.Sprint42.Deletion

#print axioms XuGap.Sprint42.Deletion.exchange_kernel
#print axioms XuGap.Sprint42.Deletion.marked_single
#print axioms XuGap.Sprint42.Deletion.profiled_trace
#print axioms XuGap.Sprint42.Deletion.mixed_raw
