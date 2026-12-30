import OriginalActualCountableSandwichPath851
import Mathlib.Tactic

/-! Actual complete countable signed sandwiched endpoint read. Its
absolute convergence is derived from the same three primitive path
rosters and their positive weights; no independent family cap. -/
namespace OriginalActualCompletePathMatrix948
open scoped Matrix BigOperators
noncomputable section
variable {l m n:Type}[Fintype l][Fintype m][Fintype n][DecidableEq m]

omit [Fintype l] [Fintype n] in
theorem sandwichWeights (A:PathMatrix l m)(E:PathMatrix m m)(B:PathMatrix m n)
    (hA:WeightsGEOne A)(hE:WeightsGEOne E)(hB:WeightsGEOne B)(k:ℕ):
    WeightsGEOne (sandwichPath A E B k):=by
  intro i j p
  exact one_le_mul_of_one_le_of_one_le (hA _ _ _)
    (one_le_mul_of_one_le_of_one_le (powWeights E hE k _ _ _) (hB _ _ _))

theorem actualSandwichCountableSigned (A:PathMatrix l m)(E:PathMatrix m m)(B:PathMatrix m n)
    (c:ℕ→ℂ)(a b q:ℝ)(ha:0≤a)(hb:0≤b)(hq:0≤q)(hl:q<1)
    (hA:PathBoth A a)(hB:PathBoth B b)(hE:PathBoth E q)(hc:∀k,‖c k‖≤1)
    (hwA:WeightsGEOne A)(hwE:WeightsGEOne E)(hwB:WeightsGEOne B)(i:l)(j:n):
    Summable (familyCoef (sandwichPath A E B) c i j) ∧
      (∑' p,familyCoef (sandwichPath A E B) c i j p)=
      ∑' k,c k*(signed A*((signed E)^k*signed B)) i j:=by
  let r:=fun k:ℕ=>a*b*q^k
  have hr:∀k,0≤r k:=fun k=>by dsimp [r]; positivity
  have hs:Summable r:=(summable_geometric_of_lt_one hq hl).mul_left (a*b)
  have h:=familySignedSum (sandwichPath A E B) c r hr hs hc
    (fun k=>(sandwichBoth A E B a b q ha hb hq hA hB hE k).1)
    (fun k=>sandwichWeights A E B hwA hwE hwB k) i j
  refine ⟨h.1,h.2.trans ?_⟩
  apply tsum_congr
  intro k
  rw [sandwichSigned]

end
end OriginalActualCompletePathMatrix948
#print axioms OriginalActualCompletePathMatrix948.sandwichWeights
#print axioms OriginalActualCompletePathMatrix948.actualSandwichCountableSigned
