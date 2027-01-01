import TargetBareDifferences.Splice

/-! One finite depth works on a whole finite-dimensional space and at all cutoffs. -/

namespace TargetBareDifferences
noncomputable section
open Matrix Paper TargetReconstruction

open Filter

def fixed (k : ℕ) (r : ℝ) (F : End) : End := (field r F).comp (prepare k)

def coordinate (k : ℕ) (i : Fin 4) : End := (embed k).comp ((derivative i).comp (prepare k))

theorem fixed_seed (v : Bare) : ∀ᶠ k in atTop, ∀ r F, fixed k r F v = F v := by
  filter_upwards [preset v] with k h r F
  rw [fixed, LinearMap.comp_apply, h, keep]

theorem preset_span (v : Finset Bare) :
    ∀ᶠ k in atTop, ∀ u ∈ Submodule.span ℂ (↑v : Set Bare), prepare k u = writePath [] u := by
  have h : ∀ᶠ k in atTop, ∀ u ∈ v, prepare k u = writePath [] u :=
    (eventually_all_finset v).mpr fun u _ => preset u
  filter_upwards [h] with k hk
  intro u hu
  refine Submodule.span_induction (p := fun y _ => prepare k y = writePath [] y)
    (fun y hy => hk y hy) ?_ ?_ ?_ hu
  · rw [map_zero, map_zero]
  · intro x y _ _ a b
    rw [map_add, map_add, a, b]
  · intro r y _ a
    rw [map_smul, map_smul, a]

theorem preset_linear {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (f : V →ₗ[ℂ] Bare) :
    ∀ᶠ k in atTop, (prepare k).comp f = (writePath []).comp f := by
  let b := Module.finBasis ℂ V
  have h : ∀ᶠ k in atTop, ∀ i, prepare k (f (b i)) = writePath [] (f (b i)) :=
    eventually_all.mpr fun i => preset (f (b i))
  filter_upwards [h] with k hk
  exact b.ext hk

theorem fixed_map {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (f : V →ₗ[ℂ] Bare) :
    ∀ᶠ k in atTop, ∀ r F, (fixed k r F).comp f = F.comp f := by
  filter_upwards [preset_linear f] with k h r F
  apply LinearMap.ext
  intro v
  change field r F (((prepare k).comp f) v) = _
  rw [h, LinearMap.comp_apply, keep, LinearMap.comp_apply]

theorem fixed_derivative (k : ℕ) (i : Fin 4) (r : ℝ) (F : End) (v : Bare) :
    fixed k r F (coordinate k i v) = centred r (unit i) (fixed k r F v) := by
  simp only [fixed, coordinate, LinearMap.comp_apply, retract, field_derivative, unit]

theorem fixed_sites (k : ℕ) {N : ℕ+} (x : Paper.Lattice N) (r : ℝ)
    (F : End) (i : Fin 4) (v : Bare) :
    observe x (fixed k r F (coordinate k i v)) =
      (r : ℂ) • (OneSite.shift N i (observe x (fixed k r F v)) -
        TargetProductBridge.shiftInv N i (observe x (fixed k r F v))) := by
  simp only [fixed, coordinate, LinearMap.comp_apply, retract]
  exact on_sites _ _ _ _ _

def adapted (k : ℕ) (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (F : ℕ → ℕ → End) (m n : ℕ) : End :=
  fixed k (N m n / (2 * p m) : ℝ) (F m n)

def adaptedCentral (k : ℕ) (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (F : ℕ → ℕ → End) :
    TargetProductBridge.BareCentralDiff p N (adapted k p N F) where
  D := coordinate k
  lat := fun i v => Eventually.of_forall fun m => Eventually.of_forall fun n U =>
    congrFun (fixed_sites k (N := N m n) 0 (N m n / (2 * p m) : ℝ) (F m n) i v) U

end
end TargetBareDifferences

#print axioms TargetBareDifferences.fixed
#print axioms TargetBareDifferences.coordinate
#print axioms TargetBareDifferences.fixed_seed
#print axioms TargetBareDifferences.preset_span
#print axioms TargetBareDifferences.preset_linear
#print axioms TargetBareDifferences.fixed_map
#print axioms TargetBareDifferences.fixed_derivative
#print axioms TargetBareDifferences.fixed_sites
#print axioms TargetBareDifferences.adapted
#print axioms TargetBareDifferences.adaptedCentral
