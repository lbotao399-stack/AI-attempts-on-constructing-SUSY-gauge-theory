import PhysicalSelection.PhysicalCatalogue
import XuGap.ActualOriginalFixedSlabGrade
import XuGap.ActualOriginalFixedSlabCenter

/-! Sample each odd observation as a bounded positive-time integral.
The support margin identifies its read without clamping the profile. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 3000000
variable {H W I J G Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [AddCommGroup W] [Module ℂ W] [Group G] [TopologicalSpace G]
    [Encodable I] [Encodable J] {S : JointSpectrum H}
    {F : ContinuumFields S.resolution (Bool × W)} [MeasurableSpace Λ]
    {p : Set Λ → H →L[ℂ] H} (P : ActualCentralPVM (F := F) p)
    (D : PhysicalCatalogue F p I J G)
    (M : Bool × W → OriginalU06HeatFamily851 S)
    (hM : ∀ i f, (F.smear i f).act = originalU06ActualSmear851 (M i) f)
    (h0 : S.cut 0 F.vacuum = F.vacuum)

structure ObservedSlabs (W : Type) where
  label : ℕ → W
  scale : ℕ → ℝ
  positive : ∀ n, 0 < scale n
  ε : ℝ
  r : ℕ → ℝ
  hr : ∀ n, 0 < r n
  t : ℕ → Momentum → ℝ
  y : ℕ → Momentum → Momentum
  ht : ∀ n, Continuous (t n)
  hy : ∀ n, Continuous (y n)
  f : ℕ → Momentum → ℂ
  hf : ∀ n, Continuous (f n)
  compact : ∀ n, HasCompactSupport (f n)
  margin : ∀ n x, f n x ≠ 0 → r n ≤ t n x ∧ r n ≤ (scale n)*ε - t n x

variable (U : ObservedSlabs W)
local notation "entry" => (fun n => M (true,U.label n))
local notation "len" => (fun n => U.scale n * U.ε)

def ObservedSlabs.op (n : ℕ) : H →L[ℂ] H :=
  originalU10FixedSlab851 (entry n) (U.r n) (len n) (U.hr n) (U.t n) (U.y n)
    (U.ht n) (U.hy n) (U.f n) (U.hf n) (U.compact n)

omit [AddCommGroup W] [Module ℂ W] in
theorem ObservedSlabs.read (n : ℕ) (u v : H) :
    ⟪u,U.op M n v⟫_ℂ = ∫ x, U.f n x *
      ⟪u,originalU10SlabPointKernel851 (entry n) (U.t n x - U.r n) (U.r n)
        (len n - U.t n x - U.r n) (U.y n x) v⟫_ℂ := by
  exact originalU10FixedSlab_read851 (entry n) (U.r n) (len n) (U.hr n) (U.t n) (U.y n)
    (U.ht n) (U.hy n) (U.f n) (U.hf n) (U.compact n) (U.margin n) u v

include D hM in
theorem ObservedSlabs.grade (n : ℕ) :
    F.grade.sign * U.op M n = -(U.op M n * F.grade.sign) :=
  actualOriginalFixedSlabGrade F M hM (before_grade D.bare D.dense).2 (true,U.label n)
    (D.parity _) (U.r n) (len n) (U.hr n) (U.t n) (U.y n)
    (U.ht n) (U.hy n) (U.f n) (U.hf n) (U.compact n)

include P D hM h0 in
theorem ObservedSlabs.center (n : ℕ) (A : Set Λ) (ha : MeasurableSet A) :
    Commute (p A) (U.op M n) :=
  actualOriginalFixedSlabCenter F M hM D.dense h0 D.trans p P (true,U.label n)
    (U.r n) (len n) (U.hr n) (U.t n) (U.y n)
    (U.ht n) (U.hy n) (U.f n) (U.hf n) (U.compact n) A ha

#print axioms XuGap.NativeSchwartz.ObservedSlabs
#print axioms XuGap.NativeSchwartz.ObservedSlabs.op
#print axioms XuGap.NativeSchwartz.ObservedSlabs.read
#print axioms XuGap.NativeSchwartz.ObservedSlabs.grade
#print axioms XuGap.NativeSchwartz.ObservedSlabs.center
end XuGap.NativeSchwartz
