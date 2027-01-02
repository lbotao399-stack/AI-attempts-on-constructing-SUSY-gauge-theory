import Su2Weighted.Adjoints

/-! Ordered products in the log-Pfaffian response. Every block may have repeated marks. The trace pays once for a trace-class insertion and no factor for the ambient volume. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

theorem trace_value {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : Matrix I I ℂ} {r : ℝ} (h : TraceBound A r) : ‖A.trace‖ ≤ r := by
  have hh := h.2 1
  rwa [mul_one,norm_one,mul_one] at hh

theorem trace_weight {I : Type} [Fintype I] (f : I → ℝ) (A : Matrix I I ℂ) :
    (weight f f A).trace = A.trace := by
  simp [Matrix.trace,Matrix.diag_apply,entry]

variable [NeZero n] {t M m β : ℝ} {U : Config (n*3)} {f : Site (n*3) → ℝ}

def factor (U : Config (n*3)) (m : ℝ) (L : List (Rotation (n*3))) : Op (n*3) :=
  (lifted U m)⁻¹ * original L (fun V => lifted V m) U

def cost (M : ℝ) (L : List (Rotation n)) :=
  320000000000 * (1+M) * loss (width M) (L.map tangent)

theorem one_factor (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (hm : 0 ≤ m) (hM : m ≤ M) (ht : 0 ≤ t) (hp : t ≤ width M) (hf : Slope t f)
    (L : List (Rotation (n*3))) (hl : L ≠ []) :
    TraceBound (weight (slots f) (slots f) (factor U m L)) (cost M L) := by
  have hi := (physical_inverse h hm hM ht hp hf (lifted U m) (by simp)).1
  have hd := (marked_lift h hm hM ht hp hf).1.2 L hl
  rw [factor,compose _ (slots f)]
  apply (hd.left _).mono
  exact (mul_le_mul_of_nonneg_right hi hd.nonneg).trans_eq (by unfold cost; ring)

theorem ordered_factors (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (hm : 0 ≤ m) (hM : m ≤ M) (ht : 0 ≤ t) (hp : t ≤ width M) (hf : Slope t f)
    (P : List (List (Rotation (n*3)))) (hne : ∀ L ∈ P, L ≠ []) :
    ‖weight (slots f) (slots f) (P.map (factor U m)).prod‖ ≤ (P.map (cost M)).prod := by
  induction P with
  | nil => simp [identity]
  | cons L P ih =>
    have ha := one_factor h hm hM ht hp hf L (hne L (List.mem_cons_self))
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,compose _ (slots f)]
    exact (norm_mul_le _ _).trans (mul_le_mul ha.1 (ih (fun J hj => hne J (List.mem_cons_of_mem _ hj)))
      (norm_nonneg _) ha.nonneg)

theorem response_cycle (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (hm : 0 ≤ m) (hM : m ≤ M) (ht : 0 ≤ t) (hp : t ≤ width M) (hf : Slope t f)
    (P : List (List (Rotation (n*3)))) (hp' : P ≠ []) (hne : ∀ L ∈ P, L ≠ []) :
    TraceBound (weight (slots f) (slots f) (P.map (factor U m)).prod) (P.map (cost M)).prod ∧
    ‖(P.map (factor U m)).prod.trace‖ ≤ (P.map (cost M)).prod := by
  suffices hh : TraceBound (weight (slots f) (slots f) (P.map (factor U m)).prod)
      (P.map (cost M)).prod by
    exact ⟨hh,by simpa only [trace_weight] using trace_value hh⟩
  cases P with
  | nil => contradiction
  | cons L P =>
    have ha := one_factor h hm hM ht hp hf L (hne L (List.mem_cons_self))
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,compose _ (slots f)]
    apply (ha.right _).mono
    exact mul_le_mul_of_nonneg_left
      (ordered_factors h hm hM ht hp hf P (fun J hj => hne J (List.mem_cons_of_mem _ hj))) ha.nonneg

end XuGap.Su2Construction.Weighted
end
