import SelectedSector.ProbeSum
import SelectedSector.LabelRead

/-! Finite common-space tests. The label list may be redundant.
A different number and scale of compact insertions can be used at
each finite stage. No atoms of the central probability enter. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {H W Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] [MeasurableSpace Λ]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution (Bool × W)}
    {C : Common S F Λ} {Q bar : Fin 2 → Module.End ℂ W} {s : W}
    {J : Current Q bar s} {D : Catalogue W} {a : OriginalRealCompactTest}
variable {K : Λ → Type} [∀ l, NormedAddCommGroup (K l)] [∀ l, InnerProductSpace ℂ (K l)]
    [∀ l, CompleteSpace (K l)] {T : ∀ l, JointSpectrum (K l)}
    {G : ∀ l, ContinuumFields (T l).resolution (Bool × W)} {R : Roster C T G}

structure CommonTests (F : ContinuumFields S.resolution (Bool × W)) (D : Catalogue W) where
  span : Submodule.span ℂ (range D.label) = ⊤
  target : ℕ → W →ₗ[ℂ] ℂ
  detect : ∀ w, (∀ k, target k w = 0) → w = 0
  finite : ∀ k n, ∀ ε : ℝ, 0 < ε → ∃ r : ProbeSum F, ∀ i ≤ n,
    ‖S.cut 0 (r.vector (D.label i)) - target k (D.label i) • (F.vacuum:H)‖^2 < ε

variable (M : CommonTests F D)

def CommonTests.test (k n : ℕ) : ProbeSum F :=
  (M.finite k n ((1/2:ℝ)^n) (by positivity)).choose

theorem CommonTests.errors (k i : ℕ) :
    Summable fun n => ‖S.cut 0 ((M.test k n).vector (D.label i)) -
      M.target k (D.label i) • (F.vacuum:H)‖^2 := by
  rw [←summable_nat_add_iff i]
  have hs := (summable_nat_add_iff i).mpr (summable_geometric_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num))
  refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_) hs
  exact ((M.finite k (n+i) ((1/2:ℝ)^(n+i)) (by positivity)).choose_spec i
    (Nat.le_add_left i n)).le

def CommonTests.carries (R : Roster C T G) : Prop :=
  ∀ k n i j, R.contains (((M.test k n).row j).word (D.label i))

theorem CommonTests.reads (B : ∀ l, Tags (G l) Q bar)
    (hd : ∀ l, (G l).conjugate = F.conjugate) (hc : M.carries R) (k i : ℕ) :
    ∀ᵐ l ∂C.ν, Tendsto (fun n => (M.test k n).read (B l) (D.label i)) atTop
      (𝓝 (M.target k (D.label i))) := by
  have h (n : ℕ) := (M.test k n).transfer B hd (hc k n i)
  have h₁ := Common.response_limit (b:=fun _ => 1) (z:=M.target k (D.label i)) h
    (by simp only [one_smul]; exact M.errors k i)
  simpa only [one_mul] using h₁

#print axioms XuGap.SelectedSector.CommonTests
#print axioms XuGap.SelectedSector.CommonTests.test
#print axioms XuGap.SelectedSector.CommonTests.errors
#print axioms XuGap.SelectedSector.CommonTests.carries
#print axioms XuGap.SelectedSector.CommonTests.reads
end XuGap.SelectedSector
