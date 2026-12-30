import CanonicalBlocks.Representatives
import CanonicalBlocks.Table

/-! Use branch positions, including equal-valued repetitions. Inject only after the true comparison substitutions. -/
namespace XuGap.CanonicalBlocks
noncomputable section
open scoped BigOperators
open PhysicalKeys
open GroupedPaths
variable {F S : Type} [DecidableEq F] (j : F × Bool ↪ S)
    (p : List S) (hp : p.Nodup) (awayFrom : ∀ i ∈ p, ∀ t, i ≠ j t)
    (w : List (F × Bool))

theorem positional_sum {A B : Type} [AddCommMonoid B] (l : List A) (f : A → B) :
    (l.map f).sum = ∑ i : Fin l.length, f (l.get i) := by
  have e := List.map_ofFn (f := l.get) (g := f)
  rw [List.ofFn_get] at e
  rw [e,List.sum_ofFn]
  rfl

abbrev branch := Fin (reduce w).length

def surviving (i : branch w) := p ++ ((reduce w).get i).2.map j

theorem unique (i : branch w) (hp : p.Nodup) (apart : ∀ k ∈ p, ∀ t, k ≠ j t) :
    (surviving j p w i).Nodup := by
  refine List.nodup_append.mpr ⟨hp,no_repetition w ((reduce w).get_mem i) j,?_⟩
  intro k hk l hl
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hl
  exact apart k hk t

def branchKey (i : branch w) := embedding (surviving j p w i) (unique j p w i hp awayFrom)

theorem retained_length (i : branch w) :
    (surviving j p w i).length = p.length + ((reduce w).get i).2.length := by
  rw [surviving,List.length_append,List.length_map]

def multiplier (h : ℝ) (i : branch w) :=
  ((reduce w).get i).1 * (h:ℂ)^(surviving j p w i).length

theorem multiplier_norm {h : ℝ} (hh : 0 ≤ h) (i : branch w) :
    ‖multiplier j p w h i‖ = ‖((reduce w).get i).1‖ * h^(surviving j p w i).length := by
  rw [multiplier,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hh]

end
end XuGap.CanonicalBlocks
#print axioms XuGap.CanonicalBlocks.positional_sum
#print axioms XuGap.CanonicalBlocks.branch
#print axioms XuGap.CanonicalBlocks.surviving
#print axioms XuGap.CanonicalBlocks.unique
#print axioms XuGap.CanonicalBlocks.branchKey
#print axioms XuGap.CanonicalBlocks.retained_length
#print axioms XuGap.CanonicalBlocks.multiplier
#print axioms XuGap.CanonicalBlocks.multiplier_norm
