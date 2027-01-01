import ChargeLimit.PanelTrace

/-! One-dimensional Taylor estimates on the segment, retaining an arbitrary third-derivative bound. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FreeHessian

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control weighted)
open Forest (linkSq)
variable {V : GaugeField N} {F G : Links (Free N)}

open Chart (Field Index Near mask unit hessian action diag line block massRow farRow far)
open Asymptotic.Gaussian (Axis basis matrix determinant)
open Fluctuation (energy center)
open LocalHaar (put)

variable {i j : I N} (L : Bounds c)

open Chart (Box sq link field slot)
open Force (Face faces visits)
open scoped ContDiff
variable {X Y Z : Chart.Field N} {p : Face N} {u v : U N} {t : ℝ}

open LogDet (speed)
variable {M : ℝ}

open TraceBound (rows cols)

variable {f g k l : ℝ → ℝ}

lemma increment (hd : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt f (g s) s)
    (hb : ∀ s ∈ Icc (0:ℝ) 1, |g s| ≤ M) (ht : t ∈ Icc (0:ℝ) 1) :
    |f t - f 0| ≤ M := by
  have hu := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hd s hs).hasDerivWithinAt)
    (fun s hs => (Real.norm_eq_abs _).trans_le (hb s hs))
    (left_mem_Icc.mpr zero_le_one) ht
  rw [Real.norm_eq_abs,Real.norm_eq_abs,sub_zero,abs_of_nonneg ht.1] at hu
  exact hu.trans (mul_le_of_le_one_right ((abs_nonneg _).trans (hb t ht)) ht.2)

lemma taylor (hd : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt f (g s) s ∧
    HasDerivAt g (k s) s ∧ HasDerivAt k (l s) s ∧ |l s| ≤ M) :
    |f 1 - f 0 - g 0 - k 0/2| ≤ M := by
  have h1 (s) (hs : s ∈ Icc (0:ℝ) 1) : |k s - k 0| ≤ M :=
    increment (fun s hs => (hd s hs).2.2.1) (fun s hs => (hd s hs).2.2.2) hs
  have h2 (s) (hs : s ∈ Icc (0:ℝ) 1) : |g s - s*k 0 - g 0| ≤ M := by
    have hh (s) (hs : s ∈ Icc (0:ℝ) 1) :
        HasDerivAt (fun z => g z - z*k 0) (k s - k 0) s := by
      convert! (hd s hs).2.1.sub ((hasDerivAt_id' s).mul_const (k 0)) using 1
      ring
    simpa using increment hh h1 hs
  have hh (s) (hs : s ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun z => f z - z*g 0 - z^2*(k 0/2)) (g s - s*k 0 - g 0) s := by
    convert! ((hd s hs).1.sub ((hasDerivAt_id' s).mul_const (g 0))).sub
      (((hasDerivAt_id' s).pow 2).mul_const (k 0/2)) using 1
    ring
  have he := increment hh h2 (right_mem_Icc.mpr zero_le_one)
  simpa only [zero_mul,sub_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,one_pow,
    one_mul,sub_right_comm] using he

end ChargeLimit.FreeHessian
