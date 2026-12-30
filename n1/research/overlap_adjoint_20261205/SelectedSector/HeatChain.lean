import SelectedSector.HeatIntegral
import SelectedSector.OddDense

/-! Ordered products of original translated heat matrices, with the
rightmost field at position zero. No sorting of the word is made. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


open NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : JointSpectrum H}
variable {ι : Type} (M : ι → OriginalU06HeatFamily851 S)

structure Insert (ι : Type) where
  i : ι
  f : SpaceTest
  compact : HasCompactSupport (⇑f : Momentum → ℂ)

def Insert.act [CompleteSpace H] (a : Insert ι) : Module.End ℂ S.resolution.smooth :=
  originalU06ActualSmear851 (M a.i) a.f

def heatChain (k : ℕ → ℕ) (u : H) : List (Insert ι) → H
  | [] => u
  | a :: l => hot (M a.i) (originalWordHeatTime851 (k l.length)) a.f (heatChain k u l)

variable [CompleteSpace H]

theorem heatChain_rapid (l : List (Insert ι)) {k : ℕ → ℕ → ℕ}
    (hk : ∀ j, Tendsto (fun n => k n j) atTop atTop)
    {a : ℕ → S.resolution.smooth} {x : S.resolution.smooth} (h : Rapid S a x) :
    ∃ y : ℕ → S.resolution.smooth,
      (∀ n, heatChain M (k n) (a n) l = (y n:H)) ∧
      Rapid S y (chain (Insert.act M) x l) := by
  induction l with
  | nil => exact ⟨a,fun _ => rfl,h⟩
  | cons b l ih =>
    obtain ⟨z,hz,ha⟩ := ih
    obtain ⟨y,hy,ht⟩ := hot_rapid (M b.i) ha (hk l.length) b.f
    exact ⟨y,fun n => by rw [heatChain,hz]; exact hy n,ht⟩

theorem heatChain_limit (l : List (Insert ι)) {k : ℕ → ℕ → ℕ}
    (hk : ∀ j, Tendsto (fun n => k n j) atTop atTop) (x : S.resolution.smooth) :
    Tendsto (fun n => heatChain M (k n) x l) atTop (𝓝 (chain (Insert.act M) x l:H)) := by
  have h : Rapid S (fun _ => x) x := fun m => by simp
  obtain ⟨y,hy,ht⟩ := heatChain_rapid M l hk h
  exact ht.norm.congr' (Eventually.of_forall fun n => (hy n).symm)

theorem heatChain_same (l : List (Insert ι)) (x : S.resolution.smooth) :
    Tendsto (fun n => heatChain M (fun _ => n) x l) atTop (𝓝 (chain (Insert.act M) x l:H)) :=
  heatChain_limit M l (k:=fun n _ => n) (fun _ => tendsto_id) x

#print axioms XuGap.SelectedSector.Insert
#print axioms XuGap.SelectedSector.Insert.act
#print axioms XuGap.SelectedSector.heatChain
#print axioms XuGap.SelectedSector.heatChain_rapid
#print axioms XuGap.SelectedSector.heatChain_limit
#print axioms XuGap.SelectedSector.heatChain_same
end XuGap.SelectedSector
