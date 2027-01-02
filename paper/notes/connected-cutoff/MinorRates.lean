import MinorGrowth
import MinorRatio

/-! # Uniform normalized error at arbitrary positions -/
namespace Paper.Occupied
open MeasureTheory ConnectedCutoff Filter
open scoped Topology
noncomputable section

private theorem rate_arithmetic {N : ℕ+} {a d s : ℕ} {B M D K C : ℝ}
    (hM : 0 ≤ M) (hD : 0 < D) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hw : B ≤ K * (N.val:ℝ)^a) (hv : M / D ≤ C * (N.val:ℝ)^d)
    (hs : heatError N (a+d+d+s) * (2*C*(N.val:ℝ)^(a+d+d+s)) ≤ 1) :
    let ε := heatError N (a+d+d+s)
    2 * ε * M ≤ D ∧
    (N.val:ℝ)^s * (2 * B * ε * (M / D) * (1 + M / D)) ≤
      ε * (2*K*C*(1+C)*(N.val:ℝ)^(a+d+d+s)) := by
  intro ε
  have hε : 0 ≤ ε := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hn : (1:ℝ) ≤ (N.val:ℝ) := by exact_mod_cast N.pos
  have h1 : 1 + M/D ≤ (1+C) * (N.val:ℝ)^d := by
    rw [add_mul,one_mul]
    exact add_le_add (one_le_pow₀ hn) hv
  have hq : 0 ≤ M/D := div_nonneg hM hD.le
  constructor
  · rw [← div_le_one hD, mul_div_assoc]
    refine le_trans ?_ hs
    calc
      _ ≤ 2 * ε * (C * (N.val:ℝ)^(a+d+d+s)) :=
        mul_le_mul_of_nonneg_left
          (hv.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn (by omega)) hC))
          (by positivity)
      _ = _ := by unfold ε; ring
  calc
    _ ≤ (N.val:ℝ)^s * (2 * (K * (N.val:ℝ)^a) * ε *
            (C * (N.val:ℝ)^d) * ((1+C) * (N.val:ℝ)^d)) := by
      gcongr
    _ = _ := by simp only [pow_add]; ring

variable {N : ℕ+} {k : ℕ} {m : ℝ}

def columnError (cut : Lattice N) (μ : Measure (GaugeField (N*2)))
    (x : Fin k → Lattice N) (l : Fin k → Field) (Z : Matrix Field Field ℂ) : ℝ :=
  ‖heatMoment cut μ (column x l Z) / heatMoment cut μ (fun _ => 1) -
    baseMoment cut μ (column x l Z) / baseMoment cut μ (fun _ => 1)‖

theorem heat_rate (cut : Lattice N) {μ : Measure (GaugeField (N*2))} [IsFiniteMeasure μ]
    (h : ∀ᵐ U ∂μ, Regular (fermionLinks U)) (h0 : 0 < massPartition cut μ 0)
    (hm : 0 < m) (hm1 : m ≤ 1) (l : Fin k → Field) (Z : Matrix Field Field ℂ)
    {b c d s : ℕ} {A C : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ C)
    (hb : m⁻¹ ≤ (N.val:ℝ)^b) (hz : ∀ i, (∑ a, ‖Z (l i) a‖) ≤ A * (N.val:ℝ)^c)
    (hv : massPartition cut μ m / massPartition cut μ 0 ≤ C * (N.val:ℝ)^d)
    (hp : (((b+c)*k+d+d+s+b+9:ℕ):ℝ) ≤ Real.log (N.val:ℝ))
    (hs : heatError N ((b+c)*k+d+d+s) * (2*C*(N.val:ℝ)^((b+c)*k+d+d+s)) ≤ 1) :
    heatMoment cut μ (fun _ => 1) ≠ 0 ∧
    ∀ x : Fin k → Lattice N, (N.val:ℝ)^s * columnError cut μ x l Z ≤
      heatError N ((b+c)*k+d+d+s) *
        (2*(12*A)^k*C*(1+C)*(N.val:ℝ)^((b+c)*k+d+d+s)) := by
  have hy : 0 ≤ massPartition cut μ m := integral_nonneg fun _ => norm_nonneg _
  obtain ⟨hs',he⟩ := rate_arithmetic hy h0
    (by positivity : 0 ≤ (12*A)^k) hc (mass_row_product l Z ha hm hm1 hb hz) hv hs
  have q (x : Fin k → Lattice N) :=
    heat_quotient cut h ((b+c)*k+d+d+s) b hm hm1 hb hp x l Z h0 hs'
  exact ⟨(q (fun _ => 0)).1,fun x => (mul_le_mul_of_nonneg_left (q x).2
    (by positivity : 0 ≤ (N.val:ℝ)^s)).trans he⟩

end
end Paper.Occupied
