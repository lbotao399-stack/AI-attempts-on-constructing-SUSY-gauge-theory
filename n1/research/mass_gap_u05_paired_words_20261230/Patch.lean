import PairedWords.Shifts
import PairedWords.Separate
import LatticeMove.Reflect

/-! A torus box in integer site coordinates. Keep both endpoints of each admitted link. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.Exchange
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {S T : Set (Site n)}
open LatticeMove XuGap.ActualMicroscopicRowsU01
variable {D r : ℕ} {x y z : Site n} {U V : Config n}

def patch (x : Site n) (r : ℕ) : Set (Site n) :=
  {y | ∃ d : Fin 4 → ℤ, (∀ μ, |d μ| ≤ r) ∧ shiftSite d x = y}

theorem patch_self (x : Site n) (r : ℕ) : x ∈ patch x r :=
  ⟨0,by simp,shifts_zero x⟩

theorem patch_raise (h : r ≤ D) : patch x r ⊆ patch x D := by
  rintro _ ⟨d,hd,rfl⟩
  exact ⟨d,fun μ => (hd μ).trans (by exact_mod_cast h),rfl⟩

theorem patch_add (h : y ∈ patch x r) : patch y D ⊆ patch x (r+D) := by
  obtain ⟨u,hu,rfl⟩ := h
  rintro _ ⟨v,hv,rfl⟩
  refine ⟨u+v,fun μ => ?_,(shifts_comp _ _ _).symm⟩
  rw [Pi.add_apply,Nat.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (hu μ) (hv μ))

theorem patch_forward (x : Site n) (μ : Fin 4) : advance x μ ∈ patch x 1 := by
  refine ⟨fun ν => if ν = μ then 1 else 0,fun ν => by dsimp only; split <;> norm_num,site_ext ?_⟩
  intro ν
  rw [coord_shift,coord_advance,class_cast]
  split <;> simp

theorem patch_back (x : Site n) (μ : Fin 4) : retreat x μ ∈ patch x 1 := by
  refine ⟨fun ν => if ν = μ then -1 else 0,fun ν => by dsimp only; split <;> norm_num,site_ext ?_⟩
  intro ν
  rw [coord_shift,coord_retreat,class_cast]
  split <;> simp [sub_eq_add_neg]

def OnLinks (S : Set (Site n)) (U V : Config n) : Prop :=
  ∀ x ∈ S, ∀ μ, advance x μ ∈ S → U (x,μ) = V (x,μ)

theorem OnLinks.restrict (h : OnLinks S U V) (ht : T ⊆ S) : OnLinks T U V :=
  fun _ hx μ hy => h _ (ht hx) μ (ht hy)

theorem OnLinks.smaller (h : OnLinks (patch x D) U V) (hy : y ∈ patch x r)
    {d : ℕ} (hd : r + d ≤ D) : OnLinks (patch y d) U V :=
  h.restrict ((patch_add hy).trans (patch_raise hd))

#print axioms PairedWords.patch
#print axioms PairedWords.patch_self
#print axioms PairedWords.patch_raise
#print axioms PairedWords.patch_add
#print axioms PairedWords.patch_forward
#print axioms PairedWords.patch_back
#print axioms PairedWords.OnLinks
#print axioms PairedWords.OnLinks.restrict
#print axioms PairedWords.OnLinks.smaller

end PairedWords
end
