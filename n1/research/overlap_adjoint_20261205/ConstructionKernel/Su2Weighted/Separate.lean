import Su2Weighted.Inverse
import Su2Weighted.Hilbert

/-! Operator and Hilbert–Schmidt decay on arbitrary fine or coarse site sets. Coarse sites lie at their actual fine roots. -/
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

variable {p k : ℕ} {t K : ℝ}

def Decay (X : Finset (Site n)) (Y : Finset (Site l)) (A : Matrix (Slot n) (Slot l) ℂ)
    (K t : ℝ) (k : ℕ) : Prop :=
  ‖cut (fibers X) (fibers Y) A‖ ≤ K * Real.exp (-(t*k)) ∧
    hilbert (cut (fibers X) (fibers Y) A) ≤
      Real.sqrt (12 * min (X.card:ℝ) (Y.card:ℝ)) * (K * Real.exp (-(t*k)))

theorem decay [NeZero n] [NeZero l] [NeZero p] (ht : 0 ≤ t)
    (ι : Site n → Site p) (κ : Site l → Site p)
    (X : Finset (Site n)) (Y : Finset (Site l)) (A : Matrix (Slot n) (Slot l) ℂ)
    (hs : Apart k (X.image ι) (Y.image κ))
    (hw : ∀ f : Site p → ℝ, Slope t f → ‖weight (slots (f ∘ ι)) (slots (f ∘ κ)) A‖ ≤ K) :
    Decay X Y A K t k := by
  let f := fun x => t * (distance k (Y.image κ) x : ℝ)
  have h := hw f (separator _ _ ht)
  have hb := cut_decay (fibers X) (fibers Y) A _ _ (a:=t*k) (by
    intro i hi
    change t * (distance k (Y.image κ) (ι i.1) : ℝ) = _
    rw [dist_full hs (Finset.mem_image_of_mem _ (in_fiber.mp hi))]) (by
    intro j hj
    change t * (distance k (Y.image κ) (κ j.1) : ℝ) = _
    rw [dist_zero k _ (Finset.mem_image_of_mem _ (in_fiber.mp hj)),Nat.cast_zero,mul_zero]) h
  exact ⟨hb,(site_bound _ _ _).trans (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _))⟩

def root (x : Site n) : Site (n*3) := cells n (x,0)

variable [NeZero n] {m M β : ℝ} {U : Config (n*3)}

theorem separated_average (U : Config (n*3)) (ht : 0 ≤ t) (hp : t ≤ 1/16384)
    (X : Finset (Site n)) (Y : Finset (Site (n*3))) :
    (Apart k (X.image root) Y → Decay X Y (average U) 2 t k) ∧
    (Apart k Y (X.image root) → Decay Y X (average U)ᵀ 2 t k) := by
  constructor
  · intro h
    apply decay ht root id _ _ _ (by simpa using h)
    exact fun f hf => (average_bound U ht hp hf).1
  intro h
  apply decay ht id root _ _ _ (by simpa using h)
  exact fun f hf => (average_bound U ht hp hf).2

theorem separated_inverse (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m) (hM : m ≤ M)
    (ht : 0 ≤ t) (h₁ : t ≤ 1/(100000000000*(1+M)))
    (X Y : Finset (Site (n*3))) (hs : Apart k X Y) :
    ∀ A ∈ ({lifted U m, charge * lifted U m} : Set (Op (n*3))),
      Decay X Y A⁻¹ 20000 t k ∧ Decay X Y (star A)⁻¹ 20000 t k := by
  intro A ha
  constructor
  · apply decay ht id id _ _ _ (by simpa using hs)
    exact fun _ hf => (physical_inverse h hm hM ht h₁ hf A ha).1
  apply decay ht id id _ _ _ (by simpa using hs)
  exact fun _ hf => (physical_inverse h hm hM ht h₁ hf A ha).2

end XuGap.Su2Construction.Weighted
end
