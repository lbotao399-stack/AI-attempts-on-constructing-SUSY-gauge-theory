import PairedWords.ColorBox
import PairedWords.SpinBox

/-! Use the dimension already carried by each lattice factor. The bound is uniform over its free coefficients. -/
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

def InPatch (x : Site n) (D : ℕ) (G : Config n → Obs n) : Prop :=
  (∀ U, G U ∈ localized (patch x D)) ∧ ∀ U V, OnLinks (patch x D) U V → G U = G V

theorem InPatch.multiply {f g : Config n → Obs n} (hf : InPatch x D f) (hg : InPatch x D g) :
    InPatch x D (fun U => f U * g U) :=
  ⟨fun U => local_product (hf.1 U) (hg.1 U),fun U V h => by dsimp only; rw [hf.2 U V h,hg.2 U V h]⟩

theorem InPatch.scale {f : Config n → Obs n} (hf : InPatch x D f) (c : ℂ) :
    InPatch x D (fun U => c • f U) :=
  ⟨fun U => Submodule.smul_mem _ _ (hf.1 U),fun U V h => by dsimp only; rw [hf.2 U V h]⟩

theorem factor_box (p : Factor) (hd : p.1.weight ≤ D) : InPatch x D (fun U => factorAt U x p) := by
  rcases p with ⟨l,a⟩
  cases l with
  | curv ds ρ σ =>
    change 4 + 2 * ds.length ≤ D at hd
    exact ⟨fun U => local_scalar _ _,fun U V h => by
      dsimp only
      rw [factorAt,factorAt,local_color ds h (by omega)]⟩
  | gluino ds α =>
    change 3 + 2 * ds.length ≤ D at hd
    exact ⟨fun U => local_spin_row U ds (x,α,a) (by omega),fun U V h => by
      dsimp only
      rw [factorAt,factorAt]
      exact congrArg row (funext fun j => spin_local ds (x,α,a) j h (by omega))⟩

#print axioms PairedWords.InPatch
#print axioms PairedWords.InPatch.multiply
#print axioms PairedWords.InPatch.scale
#print axioms PairedWords.factor_box

end PairedWords
end
