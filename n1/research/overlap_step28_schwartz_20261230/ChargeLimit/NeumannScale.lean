import ChargeLimit.NeumannEnergy

/-! Exact cancellation of cell volume and mesh factors in the discrete covariance estimate. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Brascamp.Mesh

variable {I : Type} {n : ℕ+} {r h κ : ℝ}
variable {k l : Key I n} {x y : Space I} {i j : I}
variable [Fintype I] {F G : ℝ → Space I → ℝ} {f g : Space I → ℝ}
variable {V : Space I → ℝ} {m : I → ℝ} {v : Space I}

lemma rescale {a b c d e e' u u' z : ℝ}
    (hh : 0 < h) (ha : 0 ≤ a)
    (hc : 2 * (κ * h^2) * |a*b - c*d| ≤ a * (e+e'))
    (hu : e ≤ h^2*u) (hv : e' ≤ h^2*u') :
    2*κ * |z*a * (z*b) - z*c * (z*d)| ≤ z*a * (z*u+z*u') := by
  have hb := hc.trans (mul_le_mul_of_nonneg_left (add_le_add hu hv) ha)
  have hd : 2*κ * |a*b - c*d| ≤ a * (u+u') := by
    apply le_of_mul_le_mul_left _ (show 0 < h^2 by positivity)
    linarith only [hb]
  rw [show z*a * (z*b) - z*c * (z*d) = z^2*(a*b-c*d) by ring,abs_mul,abs_of_nonneg (sq_nonneg z)]
  linarith only [mul_le_mul_of_nonneg_left hd (sq_nonneg z)]

theorem Strong.approximants (hs : Strong r κ m V) (hr : 0 < r)
    (hm : ∀ i, 0 < m i) (hk : 0 ≤ κ) (hd : Potential r V) (f g : Space I → ℝ) :
    ∀ᶠ n in atTop,
      2*κ * |sample r (fun _ => density V) n * sample r (fun _ x => density V x * f x * g x) n -
        sample r (fun _ x => density V x * f x) n * sample r (fun _ x => density V x * g x) n| ≤
      sample r (fun _ => density V) n * (sample r (budget V m f) n +
        sample r (budget V (fun i => (m i)⁻¹) g) n) := by
  filter_upwards [hs.lower hr hd] with n hn
  have hb := (reversible V r n).covariance (connected I n) hm
    (show 0 ≤ κ * width r n ^ 2 by positivity) hn (f ∘ point r) (g ∘ point r)
  have hw : 0 ≤ ∑ k : Key I n, weight V r k :=
    Finset.sum_nonneg fun k _ => (reversible V r n).weight k |>.le
  exact rescale (z:=width r n ^ Fintype.card I) (width_pos hr n) hw hb
    (major hr hm V f n) (major hr (fun i => inv_pos.mpr (hm i)) V g n)

end ChargeLimit.Brascamp.Mesh
