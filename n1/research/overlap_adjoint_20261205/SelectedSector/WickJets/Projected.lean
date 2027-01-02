import WickJets.Powers
import GroupedPaths.InverseFormula

/-! The original rectangular Gram inverse from the two grouped defects. Only the right defect and the seed are marked. A left witness with no differentiability suffices to prove the identity. -/
namespace XuGap.WickJets
noncomputable section
open scoped BigOperators

open GroupedPaths
variable {Ω I Y : Type} [MeasurableSpace Ω]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E} {K : ℕ} {D α β : ℝ}
variable {J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {W : Paths Ω α I J} {R : Paths Ω α J J}
    (T : Walks W K u D) (V : Walks R K u D)
    {q d : ℝ} (hq : 0 ≤ q) (lt : q < 1) (ht : R.both q)
    (ha : 0 ≤ α)

omit [MeasurableSpace Ω] [DecidableEq I] in
theorem solve_price (hd : 0 ≤ d) (hw : W.both d) :
    (W.mul (R.remainder hq lt ht 0)).both (d/(1-q)) := by
  have b := Paths.mul_both hd (div_nonneg (pow_nonneg hq 0) (sub_pos.mpr lt).le) hw
    (R.remainder_both hq lt ht 0)
  simpa only [pow_zero,mul_one_div] using b

variable {P : E → Ω → Matrix I I ℂ} {A : E → Ω → Matrix J I ℂ} {B : E → Ω → Matrix I J ℂ}
    (hp : ∀ a z, P a z * P a z = P a z) (he : ∀ a z, A a z * P a z = A a z)
    (seed : ∀ a z, (T.evaluate a).read z = P a z * B a z)
    (right : ∀ a z, (V.evaluate a).read z = 1 - A a z * B a z)
    (left : ∀ a, Admits α (fun z => P a z - B a z * A a z) q)

include ha hp he seed right left in
theorem solve (a : E) :
    Resolves (P a) (A a) ((T.mul (V.remainder hq lt ht 0)).evaluate a).read := by
  let C := (T.mul (V.remainder hq lt ht 0)).evaluate a
  have cr (z : Ω) : C.read z =
      P a z * B a z * ((V.evaluate a).remainder hq lt (V.both a ht) 0).read z := by
    unfold C
    rw [Walks.mul_at,Walks.remainder_at,Paths.mul_read _ _ ha,seed]
  have ok (z : Ω) : P a z * C.read z = C.read z ∧ A a z * C.read z = 1 := by
    rw [cr]
    apply projected_resolves _ _ _ (hp a z) (he a z)
    rw [← right a z]
    exact (V.evaluate a).neumann_right hq lt (V.both a ht) ha z
  refine ⟨fun z => (ok z).1,fun z => ?_,fun z => (ok z).2⟩
  obtain ⟨F,hF,e⟩ := left a
  apply projected_left _ _ (B a z) _ (hp a z) (he a z) (ok z).1 (ok z).2
    ((F.remainder hq lt hF 0).read z)
  dsimp only at e
  rw [← e z]
  exact F.neumann_left hq lt hF ha z

include ha hp he seed right left in
theorem gram_read (a : E) (z : Ω) :
    ((T.mul (V.remainder hq lt ht 0)).evaluate a).read z =
      P a z * (A a z).conjTranspose * (A a z * (A a z).conjTranspose)⁻¹ :=
  (solve T V hq lt ht ha hp he seed right left a).original z

end
end XuGap.WickJets
#print axioms XuGap.WickJets.solve_price
#print axioms XuGap.WickJets.solve
#print axioms XuGap.WickJets.gram_read
