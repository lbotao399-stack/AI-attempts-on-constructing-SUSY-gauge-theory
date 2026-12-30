import XuGap.SharpLowSymbols
import XuGap.SharpLowDiagonal
import XuGap.SharpLowTransfer

/-!
# Exact recovery on the full closed lower window
-/

noncomputable section
open LinearMap XuGap.Sprint07
open scoped InnerProductSpace
namespace XuGap.SharpLow

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype ι]
    (b : OrthonormalBasis ι ℂ E) (e : ι → ℝ) (q c : ℝ)
    (P : E →ₗ[ℂ] E)

def Low (x : E) : Prop := ∀ i, q < e i → b.repr x i = 0

def Angle : Prop := ∀ x, Low b e q x → ‖hidden P x‖^2 ≤ c^2 * ‖x‖^2

def filter : E →ₗ[ℂ] E := multiplier b e (ramp q)

variable {q c} (hq : 0 < q) (hc : 0 < c) (hc' : c < 1)

include hq in
theorem filter_low (x : E) : Low b e q (filter b e q x) := by
  intro i hi
  rw [filter,coordinate,ramp_zero hq hi.le,Complex.ofReal_zero,zero_mul]

include hq in
theorem filter_exact (x : E) (hx : Low b e (q/4) x) : filter b e q x = x := by
  apply b.repr.injective
  apply PiLp.ext
  intro i
  rw [filter,coordinate]
  by_cases hi : e i ≤ q / 4
  · rw [ramp_one hq hi,Complex.ofReal_one,one_mul]
  · rw [hx i (lt_of_not_ge hi),mul_zero]

variable {b e P}

include hq in
theorem Angle.small (h : Angle b e q c P) (x : E) :
    ‖hidden P (filter b e q x)‖^2 ≤ c^2 * ‖x‖^2 :=
  (h _ (filter_low b e hq x)).trans
    (mul_le_mul_of_nonneg_left (multiplier_bound b e _ (ramp_sq q) x) (sq_nonneg _))

variable [FiniteDimensional ℂ E]

include hq in
theorem Angle.exact (h : Angle b e q c P) (x : E) (hx : Low b e (q/4) x) :
    recover hc hc' P (filter b e q) x = x :=
  reproduce hc hc' P _ (h.small hq) x (filter_exact b e hq x hx)

include hq in
theorem Angle.eigen (h : Angle b e q c P)
    {A : E →ₗ[ℂ] E} (ha : A.IsSymmetric) (he : ∀ i, A (b i) = (e i : ℂ) • b i)
    {r : ℝ} (hr : r ≤ q / 4) (x : E) (hx : A x = (r : ℂ) • x) :
    recover hc hc' P (filter b e q) x = x := by
  apply reproduce hc hc' P _ (h.small hq)
  rw [filter,eigenspace b e _ ha he hx,ramp_one hq hr,Complex.ofReal_one,one_smul]

#print axioms XuGap.SharpLow.Low
#print axioms XuGap.SharpLow.Angle
#print axioms XuGap.SharpLow.filter
#print axioms XuGap.SharpLow.filter_low
#print axioms XuGap.SharpLow.filter_exact
#print axioms XuGap.SharpLow.Angle.small
#print axioms XuGap.SharpLow.Angle.exact
#print axioms XuGap.SharpLow.Angle.eigen

end XuGap.SharpLow
