import ChargeLimit.ShellGap
import ChargeLimit.ShellDistance
import ChargeLimit.ShellFinite
import ChargeLimit.UltravioletMesh

/-! On a fixed compact in the article chamber all samples are distinct
and each possible choice of the marked slot has the same lower distance. -/
noncomputable section
open Paper Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Separated
open Ordered
variable {N : ℕ+} {a R δ : ℝ} {k n : ℕ}

open Cubes (sample)
open Cross (Far)
variable {K : Set (Points (k+1))} {w : Fin (k+1) → Lattice N}

lemma distinct (ho : K ⊆ chamber (k+1)) (hw : sample a w ∈ K) :
    Function.Injective w := by
  intro i j he
  by_contra hij
  have h := positive_gap ho hw hij
  simp [sample,he] at h

def rest (r : Fin (k+1)) (w : Fin (k+1) → Lattice N) := w ∘ r.succAbove

lemma distinct_rest (ho : K ⊆ chamber (k+1)) (hw : sample a w ∈ K) (r : Fin (k+1)) :
    Function.Injective (rest r w) :=
  (distinct ho hw).comp Fin.succAbove_right_injective

theorem far (ha : 0 < a) (hr : 4*R < (N:ℝ)*a) (hb : ∀ x ∈ K, ∀ i, |x i 3| ≤ R)
    (hg : SpaceGap K δ) (hw : sample a w ∈ K) (r : Fin (k+1)) :
    Far (w r) (rest r w) (radius a δ) := by
  intro i
  exact radius_le ha hr _ _ (hb _ hw (r.succAbove i)) (hb _ hw r)
    (hg _ hw _ _ (r.succAbove_ne i))

end ChargeLimit.Separated
