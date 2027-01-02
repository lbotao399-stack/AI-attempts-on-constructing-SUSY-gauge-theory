import WickJets.Coefficients
import WickJets.Concatenate

/-! Insert the varying whole coefficient and all paths into the original ordered coefficient. The factorial is the occurrence factorial even when some vertices are scalars. -/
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

variable {C₁ : ℝ} (F : Coefficients c K u C₁ w)

def unsplit (y : Finset Y) (z : Ω) (a : E) :=
  ordered (varying A V a) (varying C P a) k key (fun z i => F.value z i a) t z y

include hh in
theorem original (y : Finset Y) :
    unsplit A C k V P key t c w F y z u = ordered A C k key c t z y := by
  have e := joint_center A C k V P z hh key t y
  simp only [unsplit,ConnectedGas.ordered,F.original,e]

include ha hh in
theorem measured (y : Finset Y) :
    Measurable (fun z => unsplit A C k V P key t c w F y z a) :=
  ordered_measured (varying A V a) (varying C P a) k key ha hh
    (varying_measured A V a) (varying_measured C P a)
    (fun z i => F.value z i a) (fun i => F.measured i a) t y

include ha hd hh hs op sq g hw in
theorem signed_price :
    ∃ B : Finset Y → ℝ, (∀ y, 0 ≤ B y) ∧
      (∑ y, B y) ≤ ConnectedGas.price (net A C k key G w) t / hold A C k key t ∧
      ∀ y z a, priced K a (n*C₁ + (concatenate A C k key t).length*D) (B y)
        (unsplit A C k V P key t c w F y z) := by
  obtain ⟨B,nn,cost,point⟩ := joint_rates A C k V P ha hd hh hs op sq G g key t w hw
  let M := ∏ i, w (t i).1
  have pos : 0 ≤ M := Finset.prod_nonneg fun _ _ => hw _
  refine ⟨fun y => (M * B y) / n.factorial,fun y => div_nonneg (mul_nonneg pos (nn _))
    (Nat.cast_nonneg _),?_,?_⟩
  · rw [← Finset.sum_div,← Finset.mul_sum,ConnectedGas.price]
    refine (le_div_iff₀ (hold_pos A C k key t)).mpr ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right cost (Nat.cast_nonneg _)
  · intro y z a
    have h := ((F.product (fun i => (t i).1) z a).mul (point y z a)).divide (n.factorial:ℂ)
    rw [Complex.norm_natCast] at h
    exact h

end
end XuGap.WickJets
#print axioms XuGap.WickJets.unsplit
#print axioms XuGap.WickJets.original
#print axioms XuGap.WickJets.measured
#print axioms XuGap.WickJets.signed_price
