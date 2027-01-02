import OriginalActualPathMatrixWickRead851
import XuGap.Sprint19RegisteredWindow
import ActualU03PhysicalComponentGasJan02

/-!
Native source candidate: direct coefficient interface from the literal
actual complete three-list path matrices, original common selected
window covariance, same centered co-ordinates and shared history.
The numerical construction of these path matrices, actual term roster,
gauge/graph scalar factors and their joint integrated cap are still
source-generation obligations. No separate scalar-body value or
postselected marked Gaussian is supplied.
-/
noncomputable section
namespace XuGap.ActualU03LiteralComponentReadJan02
open XuGap.Sprint19 XuGap.ActualPathMatrixWickRead851
open OriginalActualCompletePathMatrix948
open XuGap.ActualU03PhysicalComponentGasJan02
open MeasureTheory Finset
open scoped BigOperators

variable {I G R Ω K Out J : Type}
  [Fintype I] [DecidableEq I] [DecidableEq G] [Fintype R]
  [MeasurableSpace Ω] [Fintype K] [Fintype Out] [LinearOrder Out]

/-- The actual original affine selected mean and centered comparison
Gaussian, not a conditional occupied source mean. -/
def literalRaw (H : History I Ω) (w : Windows I G) (A : Rows G R)
    (y : ℝ) (z : Ω) : I → ℝ :=
  w.mean A + (1 / Real.sqrt y) • H.coord z

/-- One complete ordered-word term after the genuine original regional
two-list reduction. The actual preprice occurrence matrices keep every
distinct path; graph/gauge/likelihood/mask signed coefficients are evaluated
on the same reconstructed raw chart, tags and shared original sector. -/
structure LiteralWordTerm (I Ω K Out : Type) where
  count : ℕ
  key : Fin count ↪ K
  openRows : (I → ℝ) → Ω → PathMatrix K Out
  pairRows : (I → ℝ) → Ω → PathMatrix K K
  scalar : (I → ℝ) → Ω → ℂ

def wordAt (T : LiteralWordTerm I Ω K Out) (h : ℝ)
    (raw : I → ℝ) (z : Ω) (out : Finset Out) : ℂ :=
  T.scalar raw z * actualPathWickRead T.key (T.openRows raw z) (T.pairRows raw z) h out

theorem wordAt_bound (T : LiteralWordTerm I Ω K Out) (h s b : ℝ)
    (raw : I → ℝ) (z : Ω) (out : Finset Out) (hh : 0 < h) (hb : 0 < b)
    (hO : PathRow (T.openRows raw z) s) (hC : PathRow (T.pairRows raw z) b)
    (hOw : ∀ i j p, 1 ≤ (T.openRows raw z).weight i j p)
    (hCw : ∀ i j p, 1 ≤ (T.pairRows raw z).weight i j p) :
    ‖wordAt T h raw z out‖ ≤
      ‖T.scalar raw z‖ * (s+2*(Real.sqrt b/h))^T.count := by
  unfold wordAt
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left
    (actualPathWickRowBound T.key (T.openRows raw z) (T.pairRows raw z)
      h s b out hh hb hO hC hOw hCw) (norm_nonneg _)

/-- Whole finite component term roster before integration, preserving all
actual signs and term divisors in their own scalar factor. -/
def componentAt (H : History I Ω) (w : Windows I G) (A : Rows G R)
    (y h : ℝ) (S : Finset J) (T : J → LiteralWordTerm I Ω K Out)
    (z : Ω) (out : Finset Out) : ℂ :=
  ∑ j ∈ S, wordAt (T j) h (literalRaw H w A y z) z out

/-- A real trial integral on the same actual normalized Used marginal:
C = original w.cov(A), mean zero in Z, beta/y in the density.
The affine mean is restored exactly once in literalRaw. -/
def integratedCoefficient (H : History I Ω) (w : Windows I G) (A : Rows G R)
    {k u : ℝ} (hA : Band (w.cov A) k u) (y β h : ℝ)
    (S : Finset J) (T : J → LiteralWordTerm I Ω K Out)
    (out : Finset Out) : ℂ :=
  H.read (hA.chart 0) (β/y) (fun z => componentAt H w A y h S T z out)

/-- All words share the actual selected chart and tagged draw. The bound
is still integrated jointly; there is no product of role integrals. -/
theorem integratedCoefficient_bound (H : History I Ω) (w : Windows I G) (A : Rows G R)
    {k u : ℝ} (hA : Band (w.cov A) k u) (y β h : ℝ)
    (S : Finset J) (T : J → LiteralWordTerm I Ω K Out)
    (out : Finset Out) (s b : J → Ω → ℝ)
    (hh : 0 < h) (hβy : 0 < β/y)
    (hRows : ∀ z j, j∈S →
      let raw := literalRaw H w A y z
      0 < b j z ∧ PathRow ((T j).openRows raw z) (s j z) ∧
        PathRow ((T j).pairRows raw z) (b j z) ∧
        (∀ i l p, 1 ≤ ((T j).openRows raw z).weight i l p) ∧
        (∀ i l p, 1 ≤ ((T j).pairRows raw z).weight i l p))
    (hi : Integrable
      (fun z => H.density (hA.chart 0) (β/y) z • componentAt H w A y h S T z out) H.base)
    (hM : Integrable (fun z => H.density (hA.chart 0) (β/y) z *
      (∑ j ∈ S, ‖(T j).scalar (literalRaw H w A y z) z‖ *
        (s j z+2*(Real.sqrt (b j z)/h))^(T j).count)) H.base) :
    ‖integratedCoefficient H w A hA y β h S T out‖ ≤
      ∫ z, H.density (hA.chart 0) (β/y) z *
       (∑ j ∈ S, ‖(T j).scalar (literalRaw H w A y z) z‖ *
        (s j z+2*(Real.sqrt (b j z)/h))^(T j).count) ∂H.base := by
  unfold integratedCoefficient History.read
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae hi.norm hM ?_)
  filter_upwards [] with z
  rw [norm_smul, Real.norm_of_nonneg (H.positive (hA.chart 0) hβy z).le]
  apply mul_le_mul_of_nonneg_left _ (H.positive (hA.chart 0) hβy z).le
  unfold componentAt
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  obtain ⟨hb, ho, hc, how, hcw⟩ := hRows z j hj
  exact wordAt_bound (T j) h (s j z) (b j z)
    (literalRaw H w A y z) z out hh hb ho hc how hcw

/-- The scalar-body activity is the literal empty output coefficient of
this same integrated source, not a separate chosen denominator. -/
def integratedBody (H : History I Ω) (w : Windows I G) (A : Rows G R)
    {k u : ℝ} (hA : Band (w.cov A) k u) (y β h : ℝ)
    (S : Finset J) (T : J → LiteralWordTerm I Ω K Out) : ℂ :=
  integratedCoefficient H w A hA y β h S T ∅

end XuGap.ActualU03LiteralComponentReadJan02
end
#print axioms XuGap.ActualU03LiteralComponentReadJan02.wordAt_bound
#print axioms XuGap.ActualU03LiteralComponentReadJan02.integratedCoefficient_bound
