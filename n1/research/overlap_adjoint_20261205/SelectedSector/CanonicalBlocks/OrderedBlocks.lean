import CanonicalBlocks.Layout
import CanonicalBlocks.ScaleBranches

/-! Pass the original ordered raw coefficient to the sum over numbered, injective branches. Every regrouping precedes the comparison contacts. -/
namespace XuGap.CanonicalBlocks
noncomputable section
open scoped BigOperators
open PhysicalKeys
open ActualWickOrderedRecords851
variable {F S : Type} [DecidableEq F] [DecidableEq S]
    {c d : S → S → ℂ} {j : F × Bool ↪ S}
    (K : comparison c d j)

variable {I T : Type} (w : I → List (F × Bool)) (areas : I → Finset T)
    (l : List I) (site : F → T)
    (inside : ∀ i ∈ l, ∀ t ∈ w i, site t.1 ∈ areas i)
    (even : ∀ i ∈ l, Even (w i).length)
open ActualWickOrderedRecords851 ActualWickLiteralPathExpansion851 ActualWickTablePolynomial851
open ActualExteriorCoefficientRead851 ActualWickLetterWeight851

open GroupedPaths
variable (p : List S) (hp : p.Nodup) (awayFrom : ∀ i ∈ p, ∀ t, i ≠ j t)
    (pref : ∀ z ∈ p, ∀ t, c z t = d z t)
    {Y : Type} [Fintype Y] [LinearOrder Y] (a : Matrix S Y ℂ)

include K inside even in
theorem original_order (y : Finset Y) :
    actualTableRead (fun _ => (Finset.univ : Finset Y).toList) a c
      (p ++ (l.flatMap w).map j) y =
    actualTableRead (fun _ => (Finset.univ : Finset Y).toList) a c
      (p ++ (incident w areas l).flatten.map j) y := by
  have eq := (incident_order K w areas l site inside even).2
  unfold rawOps at eq
  rw [actualTableRead,actualTableRead,← ops_state,← ops_state,ops_append,ops_append,eq]

include K inside even pref in
theorem ordered_read {h : ℝ} (hh : 0 < h) (y : Finset Y) :
    let u := (incident w areas l).flatten
    (h:ℂ)^y.card * actualTableRead (fun _ => (Finset.univ : Finset Y).toList) a c
      (p ++ (l.flatMap w).map j) y =
    ∑ i : branch u, multiplier j p u h i *
      wordRead a (Matrix.of d) (branchKey j p hp awayFrom u i) h y := by
  intro u
  rw [original_order K w areas l site inside even]
  exact weighted_read j p hp awayFrom u a (Matrix.of c) (Matrix.of d) K pref hh y

include K inside even in
theorem ordered_price {h r : ℝ} (hh : 0 ≤ h) (hr : 0 ≤ r) :
    let u := (incident w areas l).flatten
    (∑ i : branch u, ‖multiplier j p u h i‖ * r^(surviving j p u i).length) ≤
      (h*r)^p.length * (max 1 (Real.sqrt ((h*r)^2+1/2)))^(l.flatMap w).length := by
  intro u
  rw [← (incident_perm K w areas l site inside even).length_eq]
  exact sharp_weight j p u hh hr

end
end XuGap.CanonicalBlocks
#print axioms XuGap.CanonicalBlocks.original_order
#print axioms XuGap.CanonicalBlocks.ordered_read
#print axioms XuGap.CanonicalBlocks.ordered_price
