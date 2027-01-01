import VisibleFlow.Error
import VisibleFlow.Witness

/-! The first possible error survives in the full multi-position step at any unit conversion. This uses the actual box and smooth free symbols. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
namespace VisibleFlow

open LevelFlow (mainBlock restBlock)
open scoped Classical
variable {P : Symbol} (h : AtOrigin P)

open LevelFlow

def ev8 : DataAt 8 →ₗ[ℂ] ℂ := LinearMap.proj q8

theorem evaluate_at (A Q : Module.End ℂ (DataAt 8)) (v : DataAt 8)
    (e : A (Q v) q8 - Q (A v) q8 = 2) : mismatch A Q v ev8 := e

theorem signed_test (v : DataAt 8) (t : v p8 = 1) :
    mismatch (mainBlock (flat P h) coupled 8) (spinFlat 8) v ev8 := by
  apply evaluate_at
  have e := wrong_block h v
  rw [t,mul_one] at e
  exact e

theorem two (v : DataAt 8) (t : v p8 = 1) (z : ℂ) (ι : Type) [Fintype ι] :
    Discrepancy (flat P h) coupled spinFlat ι
      (show 0 < 8 by decide) (show 8 ≤ 8 from le_rfl) z ev8 :=
  observe (T := flat P h) (B := coupled) spinFlat ι
    (show 0 < 8 by decide) (show 8 ≤ 8 from le_rfl) z v ev8 (signed_test h v t)

theorem fails (K : Kernel) (M : ℕ) [NeZero M] (z : ℂ) (ι : Type) [Fintype ι] :
    let T := flat (table K M) (physical_origin K M)
    T.works coupled 8 ∧
      (∀ n, 0 < n → n ≤ 8 → ∀ v, Pass T (T.spin n) (coupled n) n v) ∧
      ∃ x, step T coupled z ι 8 (action T.spin ι 8 x) ≠
        action T.spin ι 8 (step T coupled z ι 8 x) := by
  have a := physical_origin K M
  refine ⟨works_eight a,own a,?_⟩
  obtain ⟨x,b⟩ := two a (fun _ => 1) rfl z ι
  exact ⟨x,b.2⟩

end VisibleFlow

#print axioms VisibleFlow.evaluate_at
#print axioms VisibleFlow.signed_test
#print axioms VisibleFlow.two
#print axioms VisibleFlow.fails
