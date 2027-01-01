import TargetBareDifferences.AllScales
import TargetBareClover.OneArray

/-! The original raw array, without a field estimate. The operator acts at every site, not merely in the limit. -/

namespace TargetBareDifferences
noncomputable section
open Matrix Paper TargetReconstruction
open TargetProductBridge Filter
open TargetBareClover (reference ColumnsMap descends allowed extend extend_on
  restriction equivariant commutes extend_real)

open TargetBareClover (waves Wave mixtures calibrated tests)
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Wave} {f : Fits}

def native : Fits := fun _ _ => reference

theorem native_valid : valid native :=
  fun _ _ => ⟨fun _ h => TargetBareClover.cancel h, equivariant⟩

theorem native_real : realRows native := fun _ _ => TargetBareClover.reflected

theorem already_fitted (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (hf : valid f) :
    mixtures (realize p N f) = realize p N f :=
  funext fun m => funext fun n => TargetBareClover.orbit_fixed (actual_turns p N hf m n)

theorem instantiate (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (Z : ℕ → ℕ → Wave) (hf : valid f) :
    ∃ (X : RawArray p N (waves Z)) (ι : Bare →ₗ[ℂ] X.R),
      IsBare X (realize p N f) ι := by
  rw [← already_fitted p N hf]
  exact TargetBareClover.raw p N Z _

variable {X : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R}

theorem lattice_rule (h : IsBare X (realize p N f) ι)
    (m n : ℕ) (x : Lattice (N m n)) (i : Fin 4) (v : Bare) :
    X.Φ m n (ι (D i v)) x =
    ((N m n / (2 * p m) : ℝ) : ℂ) •
      (OneSite.shift (N m n) i (X.Φ m n (ι v) x) - shiftInv (N m n) i (X.Φ m n (ι v) x)) := by
  have e (w : Bare) : X.Φ m n (ι w) x = observe x (realize p N f m n w) :=
    funext (h.field m n w x)
  rw [e,e]
  exact fixed_sites depth x _ (extend (f m n)) i v

theorem read_column (h : IsBare X (realize p N f) ι) (hf : valid f)
    (m n : ℕ) (x : Lattice (N m n)) (u : Field → ℂ) :
    X.Φ m n (ι (reference u)) x = observe x (f m n u) := by
  have a : realize p N f m n (reference u) = f m n u :=
    DFunLike.congr_fun (actual_columns p N hf m n) u
  rw [← a]
  exact funext (h.field m n _ x)

theorem derivative_column (h : IsBare X (realize p N f) ι) (hf : valid f)
    (m n : ℕ) (x : Lattice (N m n)) (i : Fin 4) (u : Field → ℂ) :
    X.Φ m n (ι (D i (reference u))) x =
    ((N m n / (2 * p m) : ℝ) : ℂ) •
      (OneSite.shift (N m n) i (observe x (f m n u)) -
        shiftInv (N m n) i (observe x (f m n u))) := by
  rw [lattice_rule h, read_column h hf]

end
end TargetBareDifferences

#print axioms TargetBareDifferences.native
#print axioms TargetBareDifferences.native_valid
#print axioms TargetBareDifferences.native_real
#print axioms TargetBareDifferences.already_fitted
#print axioms TargetBareDifferences.instantiate
#print axioms TargetBareDifferences.lattice_rule
#print axioms TargetBareDifferences.read_column
#print axioms TargetBareDifferences.derivative_column
