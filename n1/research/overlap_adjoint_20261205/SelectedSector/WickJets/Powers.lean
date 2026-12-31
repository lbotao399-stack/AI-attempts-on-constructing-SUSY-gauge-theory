import WickJets.Evaluate
import GroupedPaths.NeumannInverse

/-! At every parameter the varied Neumann paths realize the matrix inverse. No bound on the differentiated inverse is assumed. -/
namespace XuGap.WickJets
noncomputable section
open scoped BigOperators

open GroupedPaths
variable {Ω I Y : Type} [MeasurableSpace Ω]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E} {K : ℕ} {D α β : ℝ}
variable {J L : Type} {A B : Paths Ω α I J} {C : Paths Ω α J L}
variable (a : E)

theorem Walks.unit_at [DecidableEq I] :
    (Walks.unit (u := u) (K := K) (D := D) (I := I) (Ω := Ω) (α := α)).evaluate a = Paths.unit := rfl

theorem Walks.series_at [Fintype I] [Fintype J] {F : L → Paths Ω α I J}
    (V : ∀ l, Walks (F l) K u D) {b : L → ℝ}
    (s : Summable b) (h : ∀ l, (F l).both (b l)) :
    (Walks.series V s h).evaluate a =
      Paths.series (fun l => (V l).evaluate a) s (fun l => (V l).both a (h l)) := rfl

variable [Fintype I] [DecidableEq I] {T : Paths Ω α I I} (V : Walks T K u D)
    {q : ℝ} (hq : 0 ≤ q) (lt : q < 1) (ht : T.both q)

theorem Walks.power_at (k : ℕ) : (V.power k).evaluate a = (V.evaluate a).power k := by
  induction k with
  | zero => exact Walks.unit_at a
  | succ k ih =>
    exact (V.mul_at a (V.power k)).trans (congrArg (V.evaluate a).mul ih)

theorem Walks.remainder_at (k : ℕ) :
    (V.remainder hq lt ht k).evaluate a = (V.evaluate a).remainder hq lt (V.both a ht) k := by
  refine (Walks.series_at a (fun j => V.power (j+k)) (scalar_remainder hq lt k).summable
    (fun j => T.power_both hq ht (j+k))).trans ?_
  unfold Paths.remainder
  congr 1
  funext j
  exact V.power_at a _

theorem Walks.inverse (ha : 0 ≤ α) (z : Ω) :
    ((V.remainder hq lt ht 0).evaluate a).read z = (1 - (V.evaluate a).read z)⁻¹ := by
  rw [Walks.remainder_at,Paths.neumann_inverse _ _ _ _ ha]

end
end XuGap.WickJets
#print axioms XuGap.WickJets.Walks.unit_at
#print axioms XuGap.WickJets.Walks.series_at
#print axioms XuGap.WickJets.Walks.power_at
#print axioms XuGap.WickJets.Walks.remainder_at
#print axioms XuGap.WickJets.Walks.inverse
