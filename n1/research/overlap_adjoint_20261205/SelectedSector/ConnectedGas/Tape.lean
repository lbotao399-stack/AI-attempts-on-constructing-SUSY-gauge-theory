import PhysicalKeys.HitRead

/-! Regard a decorated input as one ordered list of signed physical letters. This permits cross-vertex sends and enforces the duplicate-key zero test on the entire list. -/
namespace XuGap.ConnectedGas
noncomputable section
open scoped BigOperators

open SignedRows RetainedPaths PhysicalKeys GroupedPaths ActualExteriorCoefficientRead851
variable {Ω Y : Type} {N n : ℕ} {α s q h : ℝ}
    (A : Paths Ω α (Fin N) Y) (C : Paths Ω α (Fin N) (Fin N)) (k : ℕ)
    (key : Fin n ↪ Fin N)

def debit (s q h : ℝ) (t : letter A C k) := charge A C k s q h 1 t.2 / h

def bill (s q h : ℝ) (v : List (letter A C k)) := (v.map (debit A C k s q h)).prod

theorem billed (s q h : ℝ) (τ : assignment A C k key) :
    bill A C k s q h (word A C k key τ) = payment A C k key s q h 1 τ := by
  rw [bill,word,List.map_map,List.finRange,List.map_ofFn,List.prod_ofFn]
  simp only [Function.comp_apply,debit,payment,Finset.prod_div_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]

theorem list_keys (v : List (letter A C k)) (ok : admissible A C k v) :
    ∃ (e : Fin v.length ↪ Fin N) (τ : assignment A C k e), v = word A C k e τ := by
  have d : Function.Injective (fun i => (v.get i).1) := by
    intro i j h
    have p : (v.map Sigma.fst).get ⟨i.val,by simp⟩ =
        (v.map Sigma.fst).get ⟨j.val,by simp⟩ := by
      simpa only [List.get_eq_getElem,List.getElem_map] using h
    have f := congrArg Fin.val ((List.Nodup.get_inj_iff ok).mp p)
    exact Fin.ext f
  let e : Fin v.length ↪ Fin N := ⟨_,d⟩
  exact ⟨e,fun i => (v.get i).2,(List.map_get_finRange v).symm⟩

theorem bill_nn (hs : 0 ≤ s) (hh : 0 ≤ h) (q : ℝ) (v : List (letter A C k)) :
    0 ≤ bill A C k s q h v := by
  rw [bill]
  apply List.prod_nonneg
  intro x hx
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
  exact div_nonneg (charge_nn A C k hs hh q 1 _) hh

end
end XuGap.ConnectedGas
#print axioms XuGap.ConnectedGas.debit
#print axioms XuGap.ConnectedGas.bill
#print axioms XuGap.ConnectedGas.billed
#print axioms XuGap.ConnectedGas.list_keys
#print axioms XuGap.ConnectedGas.bill_nn
