import PhysicalWindows.Projection
import OriginalActualNativeGeneratedFlatGap851
import OriginalActualFullGramEnergy851

/-! Evaluate only the selected increment, coordinate by coordinate. Inactive signed tree reads vanish even for a reversed step across the period seam. -/
namespace XuGap.PhysicalWindows
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeAdditiveAxialCurl851
  ActualNativeSignedRootedPredictor851 ActualNativeLocalGapRow851 ActualNativeFlatPatchGap851
  ActualNativeAxialWitnessGenerator851 ActualNativeGeneratedFlatGap851
open Sprint19 ActualFullGramEnergy851
variable {n : ℕ} [NeZero n] {B Kf Kc Kt : ℕ} {I F : Type}

def slice (active : Finset (Coordinate n)) (u : Coordinate n → ℝ) (c : Fin 3) :
    Cochain n := fun e => if (e,c) ∈ active then u (e,c) else 0

def off (active : Finset (Coordinate n)) (x : Site n) (p : List Step) :=
  ∀ f ∈ pathReads x p, ∀ c : Fin 3, (f,c) ∉ active

theorem off.zero {active : Finset (Coordinate n)} {x : Site n} {p : List Step}
    (h : off active x p) (u : Coordinate n → ℝ) (c : Fin 3) :
    sumSigned (slice active u c) x p = 0 := by
  have a := pathSum_abs_bound (slice active u c) x p 0
    (fun f hf => by simp only [slice,if_neg (h f hf c),abs_zero,le_refl])
  rw [mul_zero,abs_nonpos_iff] at a
  exact a

def expense (B Kf Kc Kt : ℕ) : ℝ :=
  ((Kt:ℝ)+4*(Kf:ℝ)+(Kc:ℝ))*((4*B:ℕ):ℝ)

def walk (e : Link n) (p q : List Step) := p ++ Sum.inl e.2 :: q

def lifted (base : Site n) (R : Finset (Link n)) (B : ℕ) : Prop :=
  ∀ f ∈ R, (∀ i, offsets base f.1 i ≤ B) ∧ offsets base f.1 f.2 + 1 < n

end
end XuGap.PhysicalWindows
#print axioms XuGap.PhysicalWindows.slice
#print axioms XuGap.PhysicalWindows.off
#print axioms XuGap.PhysicalWindows.off.zero
#print axioms XuGap.PhysicalWindows.expense
#print axioms XuGap.PhysicalWindows.walk
#print axioms XuGap.PhysicalWindows.lifted
