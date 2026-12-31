import PhysicalWindows.Tree

/-! Expand each flat functional on all positive link and color components. These entries are fixed before testing which coordinates are active. -/
namespace XuGap.PhysicalWindows
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeAdditiveAxialCurl851
  ActualNativeSignedRootedPredictor851 ActualNativeLocalGapRow851 ActualNativeFlatPatchGap851
  ActualNativeAxialWitnessGenerator851 ActualNativeGeneratedFlatGap851
open Sprint19 ActualFullGramEnergy851
variable {n : ℕ} {B Kf Kc Kt : ℕ} {I F : Type}

def spike (c : Fin 3) (z : Coordinate n) : Cochain n :=
  fun f => if (f,c) = z then 1 else 0

def entries (Q : Cochain n → ℝ) : Prop :=
  ∀ (u : Coordinate n → ℝ) (c : Fin 3),
    Q (fun f => u (f,c)) = ∑ z, Q (spike c z) * u z

variable {L M : Cochain n → ℝ}

theorem entries.at_link (e : Link n) : entries (fun a => a e) := by
  intro u c
  simp [spike]

theorem entries.zero : entries (n := n) (fun _ => 0) := by
  intro u c
  simp

theorem entries.add (h : entries L) (k : entries M) :
    entries (fun a => L a + M a) := by
  intro u c
  simp only [h u c,k u c,add_mul,Finset.sum_add_distrib]

theorem entries.sub (h : entries L) (k : entries M) :
    entries (fun a => L a - M a) := by
  intro u c
  simp only [h u c,k u c,sub_mul,Finset.sum_sub_distrib]

theorem entries.scale (h : entries L) (x : ℝ) :
    entries (fun a => x*L a) := by
  intro u c
  simp only [h u c,Finset.mul_sum,mul_assoc]

theorem entries.sum {J : Type} [Fintype J] {f : J → Cochain n → ℝ}
    (h : ∀ j, entries (f j)) : entries (fun a => ∑ j, f j a) := by
  intro u c
  simp only [fun j => h j u c,Finset.sum_mul]
  rw [Finset.sum_comm]

end
end XuGap.PhysicalWindows
#print axioms XuGap.PhysicalWindows.spike
#print axioms XuGap.PhysicalWindows.entries
#print axioms XuGap.PhysicalWindows.entries.at_link
#print axioms XuGap.PhysicalWindows.entries.zero
#print axioms XuGap.PhysicalWindows.entries.add
#print axioms XuGap.PhysicalWindows.entries.sub
#print axioms XuGap.PhysicalWindows.entries.scale
#print axioms XuGap.PhysicalWindows.entries.sum
