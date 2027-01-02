import OrderedCorrelation
import OrderedWindow

/-! # Restriction of the positive chiral variation to compact separated windows -/
set_option maxHeartbeats 700000
namespace Paper.Occupied
open MeasureTheory ConnectedCutoff Reflection
noncomputable section
variable {N : ℕ+} {j : ℕ}

def chiralWindow (N : ℕ+) (a : ℝ) (j r : ℕ) : Finset (Fin j → Lattice N) := by
  classical
  exact Finset.univ.filter fun x => orderedWindow r (fun i => position a (x i))

theorem chiralWindow_mem (a : ℝ) (r : ℕ) (x : Fin j → Lattice N) :
    x ∈ chiralWindow N a j r ↔ orderedWindow r (fun i => position a (x i)) := by
  classical
  simp [chiralWindow]

def chiralVariation (μ : Measure (GaugeField (N*2))) (a : ℝ) (j r : ℕ) :=
  ∑ x ∈ chiralWindow N a j r, ∑ b : Fin j → Bool,
    ‖sigmaSiteMoment (opposite N) μ (fun i => (x i,b i))‖

theorem chiralVariation_nonneg (μ : Measure (GaugeField (N*2))) (a : ℝ) (j r : ℕ) :
    0 ≤ chiralVariation μ a j r :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem chiralVariation_le {μ : Measure (GaugeField (N*2))} [IsFiniteMeasure μ]
    (h : ∀ᵐ U ∂μ, Regular (fermionLinks U)) (a : ℝ) (r : ℕ) (hj : j ≤ 6*N.val^4) :
    chiralVariation μ a j r ≤ massCoeff (opposite N) μ j / massPartition (opposite N) μ 0 :=
  sigma_ordered _ μ h hj (fun x => position a x 3) (chiralWindow N a j r)
    (fun x hx => orderedWindow_time ((chiralWindow_mem a r x).mp hx))

def chiralSample (N : ℕ+) (a β : ℝ) (c : SU2 → ℝ) (Z : Matrix Field Field ℂ)
    (u : Fin j → Bool) (x : Fin j → Lattice N) : ℂ :=
  (a:ℂ)^(4*j) * expectation β c (column x (fun i => .bilinear (u i)) Z)

theorem chiralWindow_bound (a β : ℝ) (c : SU2 → ℝ) (Z : Matrix Field Field ℂ)
    (u : Fin j → Bool) (r : ℕ)
    (μ : Measure (GaugeField (N*2))) [IsFiniteMeasure μ]
    (h : ∀ᵐ U ∂μ, Regular (fermionLinks U))
    (he : ∀ O : GaugeField (N*2) → Grassmann N, expectation β c O =
      baseMoment (opposite N) μ O / (massPartition (opposite N) μ 0 : ℂ))
    (hZ : ∀ b i k d, Z (.bilinear b) (.strength i k d) = 0)
    {D : ℝ} (hb : ∀ b d : Bool, ‖Z (.bilinear b) (.bilinear d)‖ ≤ D) :
    ∑ x ∈ chiralWindow N a j r, ‖chiralSample N a β c Z u x‖ ≤
      |a|^(4*j) * (2*D)^j * chiralVariation μ a j r := by
  rw [chiralVariation,Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  have ht := orderedWindow_time ((chiralWindow_mem a r x).mp hx)
  have hd : Function.Injective x :=
    fun p q e => ht.injective (congrArg (fun z => position a z 3) e)
  rw [chiralSample,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,he,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mixed_signed_bound _ h x hd u Z hZ hb) (by positivity)

end
end Paper.Occupied
