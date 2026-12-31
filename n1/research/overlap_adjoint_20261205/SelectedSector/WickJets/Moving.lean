import WickJets.Ratios
import WickJets.Operator

/-! The signed table is differentiated without absolute values on separate matchings. One exterior price works for all fields, parameters, orders and mixed directions. -/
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

variable [Fintype Y] (hh : 0 < h) (hs : 0 ≤ s) (op : A.cap s) (sq : squareRows C.price q)

include ha hd hh hs op sq in
theorem moving :
    ∃ B : Finset Y → ℝ, (∀ t, 0 ≤ B t) ∧
      (∑ t, B t) ≤ PhysicalKeys.payment A C k key s q h 1 τ / PhysicalKeys.fees A C k key 1 τ ∧
      ∀ t z a, priced K a (n*D) (B t)
        (fun w => PhysicalKeys.reading (varying A V w) (varying C P w) k key h τ z t) := by
  obtain ⟨L,eq,b⟩ := norm_budget A C k key τ ha hh hs op sq
  refine ⟨fun t => ‖L t‖,fun _ => norm_nonneg _,b,?_⟩
  intro t z a
  have var := inserted (L t) (fun i w => input A C k V P z w key τ i) (fun _ => D)
    (fun _ => 1) (input_price A C k V P ha z a key τ hd)
  simp only [eq,input_eq A C k V P ha,Finset.prod_const_one,mul_one,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at var
  exact var

end
end XuGap.WickJets
#print axioms XuGap.WickJets.moving
