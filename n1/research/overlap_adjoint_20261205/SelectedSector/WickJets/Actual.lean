import WickJets.Coherence
import WickJets.Unsplit

/-! Apply the joint exterior bound directly to the evaluated paths. The coefficient extension may be fixed on held tests, or vary at its own smaller rate. -/
namespace XuGap.WickJets
noncomputable section
open scoped BigOperators

open SignedRows RetainedPaths GroupedPaths
variable {Ω X I Y : Type} {N n k : ℕ} {α s q h : ℝ}
open scoped ContDiff
variable [MeasurableSpace Ω] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E} {K : ℕ} {D : ℝ}
variable (A : Paths Ω α (Fin N) Y) (C : Paths Ω α (Fin N) (Fin N)) (k : ℕ)
    (V : Walks A K u D) (P : Walks C K u D)
    {β ε C₁ : ℝ} (spare : β ≤ α) (hε : 0 < ε) (gap : (K:ℝ)*ε ≤ α-β)
    (hb : 0 ≤ β) (hc : 0 ≤ C₁)
    (loss : D*(1+ε⁻¹) ≤ C₁)

open ConnectedGas ActualExteriorCoefficientRead851 PhysicalKeys
variable [Fintype Y] [LinearOrder Y] (hd : 0 ≤ D)
    (hh : 0 < h) (hs : 0 ≤ s) (op : A.cap s) (sq : squareRows C.price q)
    {m b : ℕ} [NeZero m] {U : Ω → ActualFiniteSU2OverlapU01.Config m}
    {X₀ : Fin N → ActualFiniteSU2OverlapU01.Site m}
    {Y₀ : Y → ActualFiniteSU2OverlapU01.Site m}
    (G : letter (reduce A spare) (reduce C spare) k → chains m) (g : assigned (reduce A spare) (reduce C spare) k U X₀ Y₀ b G)

variable {d : I → ℕ} (key : ∀ i, Fin (d i) ↪ Fin N)
    (t : Fin n → PhysicalKeys.roster (reduce A spare) (reduce C spare) k key s q h) (c : Ω → I → ℂ) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i)

variable (F : Coefficients c K u C₁ w)

include hε gap hb loss hd hh hs op sq g hw in
theorem evaluated_price :
    ∃ B : Finset Y → ℝ, (∀ y, 0 ≤ B y) ∧
      (∑ y, B y) ≤ ConnectedGas.price (net (reduce A spare) (reduce C spare) k key G w) t /
        hold (reduce A spare) (reduce C spare) k key t ∧
      ∀ y z a, priced K a (n*C₁ +
        (concatenate (reduce A spare) (reduce C spare) k key t).length*C₁) (B y)
        (fun u => ordered (reduce (V.evaluate u) spare) (reduce (P.evaluate u) spare)
          k key (fun z i => F.value z i u) t z y) := by
  have hn : 0 ≤ C₁ := le_trans (by positivity) loss
  exact signed_price (reduce A spare) (reduce C spare) k
    (V.allow spare hε gap hd loss) (P.allow spare hε gap hd loss)
    hb hn hh hs (reduce_cap spare op) (reduce_square spare sq) G g key t c w hw F

include hε gap hd loss hh in
theorem evaluated_center (z : Ω) (y : Finset Y) :
    ordered (reduce (V.evaluate u) spare) (reduce (P.evaluate u) spare)
      k key (fun z i => F.value z i u) t z y =
    ordered (reduce A spare) (reduce C spare) k key c t z y := by
  exact original (reduce A spare) (reduce C spare) k
    (V.allow spare hε gap hd loss) (P.allow spare hε gap hd loss) z hh key t c w F y

end
end XuGap.WickJets
#print axioms XuGap.WickJets.evaluated_price
#print axioms XuGap.WickJets.evaluated_center
