import WickJets.Single
import WickJets.Array
import WickJets.Embed

/-! Evaluate a whole row against its own unsigned price. The receiver channel is constant. Zero prices require no positivity assumption or change to the original Wick normalization. -/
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
variable [LinearOrder Y] (key : Fin n ↪ Fin N) (τ : PhysicalKeys.assignment A C k key)
    (hd : 0 ≤ D)

def openRatio (i : Fin n) (y : Y) :=
  openRead (varying A V a) (varying C P a) k z (key i) y (τ i) /
    openRead (mass A) (mass C) k () (key i) y (τ i)

def pairRatio (i j : Fin n) :=
  pairRead (varying A V a) (varying C P a) k z (key i) (key j) (τ i) (τ j) /
    pairRead (mass A) (mass C) k () (key i) (key j) (τ i) (τ j)

def input (i : Fin n) : row Y (Fin N) :=
  fun t => match t with
    | none => 1
    | some (.inl y) => openRatio A C k V P z a key τ i y
    | some (.inr j) => Function.extend key (pairRatio A C k V P z a key τ i) (fun _ => 0) j

include ha hd in
theorem input_price [Fintype Y] (i : Fin n) :
    priced K a D 1 (fun w => input A C k V P z w key τ i) := by
  refine priced.pi _ hd zero_le_one fun t => ?_
  rcases t with _|y|j
  · simpa only [norm_one,input] using priced.const K a hd (1:ℂ)
  · exact priced.unit hd (open_price A C k V P ha (key i) z a y (τ i))
  · by_cases e : ∃ l, key l = j
    · obtain ⟨l,rfl⟩ := e
      simp only [input,key.injective.extend_apply]
      exact priced.unit hd (pair_price A C k V P ha (key i) (key l) z a (τ i) (τ l))
    · simp only [input,Function.extend_apply' _ _ _ e]
      exact (idle K a D).enlarge hd le_rfl (norm_nonneg _) (by simp)

include ha in
theorem input_eq [Fintype Y] (h : ℝ) (t : Finset Y) :
    tested A C k key τ h t (input A C k V P z a key τ) =
      PhysicalKeys.reading (varying A V a) (varying C P a) k key h τ z t := by
  have o : opened (PhysicalKeys.outgoing (mass A) (mass C) k key τ ())
      (input A C k V P z a key τ) =
      PhysicalKeys.outgoing (varying A V a) (varying C P a) k key τ z := by
    funext i y
    exact (open_price A C k V P ha (key i) z a y (τ i)).cancel
  have c : paired key (PhysicalKeys.paired (mass A) (mass C) k key τ ())
      (input A C k V P z a key τ) =
      PhysicalKeys.paired (varying A V a) (varying C P a) k key τ z := by
    funext i j
    simp only [paired,input,key.injective.extend_apply,mul_one]
    exact (pair_price A C k V P ha (key i) (key j) z a (τ i) (τ j)).cancel
  simp only [tested,table,MultilinearMap.coe_mk,o,c]
  rfl

end
end XuGap.WickJets
#print axioms XuGap.WickJets.openRatio
#print axioms XuGap.WickJets.pairRatio
#print axioms XuGap.WickJets.input
#print axioms XuGap.WickJets.input_price
#print axioms XuGap.WickJets.input_eq
