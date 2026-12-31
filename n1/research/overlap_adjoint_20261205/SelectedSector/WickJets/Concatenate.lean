import WickJets.Center
import ConnectedGas.Measured

/-! One signed Wick word allows contractions across the original occurrences. The fee factors over the original vertices and pays for the actual walks once. -/
namespace XuGap.WickJets
noncomputable section
open scoped BigOperators

open SignedRows RetainedPaths GroupedPaths
variable {Ω X I Y : Type} {N n k : ℕ} {α s q h : ℝ}
open scoped ContDiff
variable [MeasurableSpace Ω] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E} {K : ℕ} {D : ℝ}
variable (A : Paths Ω α (Fin N) Y) (C : Paths Ω α (Fin N) (Fin N)) (k : ℕ)
    (V : family A K u D) (P : family C K u D)
    (ha : 0 ≤ α) (i j : Fin N) (z : Ω) (a : E)

open ConnectedGas ActualExteriorCoefficientRead851 PhysicalKeys
variable [Fintype Y] [LinearOrder Y] (hd : 0 ≤ D)
    (hh : 0 < h) (hs : 0 ≤ s) (op : A.cap s) (sq : squareRows C.price q)
    {m b : ℕ} [NeZero m] {U : Ω → ActualFiniteSU2OverlapU01.Config m}
    {X₀ : Fin N → ActualFiniteSU2OverlapU01.Site m}
    {Y₀ : Y → ActualFiniteSU2OverlapU01.Site m}
    (G : letter A C k → chains m) (g : assigned A C k U X₀ Y₀ b G)

variable {d : I → ℕ} (key : ∀ i, Fin (d i) ↪ Fin N)
    (t : Fin n → PhysicalKeys.roster A C k key s q h) (c : Ω → I → ℂ) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i)

include hh in
theorem joint_center (y : Finset Y) :
    joint (varying A V u) (varying C P u) k key t z y = joint A C k key t z y :=
  list_center A C k V P z hh (concatenate A C k key t) y

include ha hd hh hs op sq g hw in
theorem joint_rates :
    ∃ B : Finset Y → ℝ, (∀ y, 0 ≤ B y) ∧
      (∏ i, w (t i).1) * (∑ y, B y) * hold A C k key t ≤ ∏ i, net A C k key G w (t i) ∧
      ∀ y z a, priced K a ((concatenate A C k key t).length*D) (B y)
        (fun b => joint (varying A V b) (varying C P b) k key t z y) := by
  obtain ⟨B,nn,cost,point⟩ := list_price A C k V P ha hd hh hs op sq G g
    (concatenate A C k key t)
  refine ⟨B,nn,?_,point⟩
  rw [total_chains,total_bill] at cost
  simp only [net,Finset.prod_div_distrib,Finset.prod_mul_distrib]
  have pos : 0 < ∏ i, fullSize A C k key G (t i) := Finset.prod_pos fun _ _ => Real.exp_pos _
  refine (le_div_iff₀ pos).mpr ?_
  rw [mul_assoc,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => hw _)
  rw [mul_comm (hold A C k key t)]
  exact cost

end
end XuGap.WickJets
#print axioms XuGap.WickJets.joint_center
#print axioms XuGap.WickJets.joint_rates
