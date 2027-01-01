import TargetBareDifferences.Common

/-! Any equivariant input on all spectator labels is retained on one common copy. The embedded inputs may have infinite-dimensional span. -/

namespace TargetBareDifferences
noncomputable section
open Matrix Paper TargetReconstruction
open TargetProductBridge Filter
open TargetBareClover (reference ColumnsMap descends allowed extend extend_on
  restriction equivariant commutes extend_real)

open TargetBareClover (waves Wave mixtures calibrated tests)
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Wave} {f : Fits}

open TargetBareClover (orbit orbit_fixed orbit_allowed mixtures complete on_columns complete_allowed)

abbrev Seeds := ℕ → ℕ → End

def code (w : Path) : End := (embed depth).comp (writePath w)

def family (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (F : Seeds) :=
  adapted depth p N (mixtures F)

def familyDiff (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (F : Seeds) :
    BareCentralDiff p N (family p N F) :=
  adaptedCentral depth p N (mixtures F)

theorem family_law (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (F : Seeds) :
    (familyDiff p N F).D = D := rfl

theorem family_turns (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (F : Seeds) (m n : ℕ) :
    allowed (family p N F m n) :=
  fun A B g => turns _ _ g (orbit_allowed _ A B g)

theorem family_fixed (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (F : Seeds) :
    mixtures (family p N F) = family p N F :=
  funext fun m => funext fun n => orbit_fixed (family_turns p N F m n)

theorem family_raw (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (Z : ℕ → ℕ → Wave) (F : Seeds) :
    ∃ (X : RawArray p N (waves Z)) (ι : Bare →ₗ[ℂ] X.R), IsBare X (family p N F) ι := by
  rw [← family_fixed p N F]
  exact TargetBareClover.raw p N Z _

theorem family_reference (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (F : Seeds) (m n : ℕ)
    (u : Field → ℂ) : family p N F m n (reference u) = orbit (F m n) (reference u) :=
  original_columns usable _ _ _

theorem family_fit (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (F : Seeds) (hf : valid f)
    (m n : ℕ) (u : Field → ℂ) :
    family p N (fun a b => complete (orbit (F a b)) (f a b)) m n (reference u) = f m n u := by
  rw [family_reference,orbit_fixed (complete_allowed (orbit_allowed _) (hf m n).1 (hf m n).2)]
  exact on_columns _ (hf m n).1 _

theorem family_path (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (F : Seeds)
    (m n : ℕ) (w : Path) (v : Bare) :
    family p N F m n (code w v) = jets (N m n / (2 * p m) : ℝ) (orbit (F m n)) w v := by
  simp only [family,adapted,code,fixed,LinearMap.comp_apply,retract,arbitrary_order,mixtures]

theorem preserves_spectators (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (F : Seeds)
    (m n : ℕ) (a : allowed (F m n)) (v : Bare) :
    family p N F m n (code [] v) = F m n v := by
  rw [family_path,orbit_fixed a]
  rfl

theorem identity_spectators (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+)
    (m n : ℕ) (v : Bare) :
    family p N (fun _ _ => LinearMap.id) m n (code [] v) = v :=
  preserves_spectators p N (fun _ _ => LinearMap.id) m n (fun _ _ _ _ _ h => h) v

theorem same_formula (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (hf : valid f) :
    family p N (fun m n => extend (f m n)) = realize p N f := by
  have e : mixtures (fun m n => extend (f m n)) = fun m n => extend (f m n) :=
    funext fun m => funext fun n => orbit_fixed (commutes _ (hf m n).1 (hf m n).2)
  unfold family
  rw [e]
  rfl

end
end TargetBareDifferences

#print axioms TargetBareDifferences.Seeds
#print axioms TargetBareDifferences.code
#print axioms TargetBareDifferences.family
#print axioms TargetBareDifferences.familyDiff
#print axioms TargetBareDifferences.family_law
#print axioms TargetBareDifferences.family_turns
#print axioms TargetBareDifferences.family_fixed
#print axioms TargetBareDifferences.family_raw
#print axioms TargetBareDifferences.family_reference
#print axioms TargetBareDifferences.family_fit
#print axioms TargetBareDifferences.family_path
#print axioms TargetBareDifferences.preserves_spectators
#print axioms TargetBareDifferences.identity_spectators
#print axioms TargetBareDifferences.same_formula
