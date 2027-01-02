import ConnectedGas.Positions

/-! A bijection of independent per-occurrence physical path choices with the choices for the full ordered list, whenever its incoming keys are distinct. -/
namespace XuGap.ConnectedGas
noncomputable section
open scoped BigOperators

open SignedRows RetainedPaths PhysicalKeys GroupedPaths ActualExteriorCoefficientRead851
variable {Ω Y I : Type} {N n : ℕ} {α s q h : ℝ}
    (A : Paths Ω α (Fin N) Y) (C : Paths Ω α (Fin N) (Fin N)) (k : ℕ)
    {d : I → ℕ} (key : ∀ i, Fin (d i) ↪ Fin N) (u : Fin n → I)

abbrev perVertex (s q h : ℝ) := ∀ i, localChoices A C k (key (u i)) s q h 1

def atWord (τ : perVertex A C k key u s q h) (i : Fin n) :
    PhysicalKeys.roster A C k key s q h := ⟨u i,τ i⟩

def packed (ok : (incoming u key).Nodup) (s q h : ℝ) :
    perVertex A C k key u s q h ≃ localChoices A C k (combined u key ok) s q h 1 :=
  (Equiv.piCurry (fun i (j : Fin (d (u i))) =>
    choice A C k s q h 1 (key (u i) j))).symm.trans
    (Equiv.piCongrLeft' (fun x : position u d =>
      choice A C k s q h 1 (address u key x)) (enumerate u d).symm)

def atSlot (τ : perVertex A C k key u s q h) (x : position u d) : letter A C k :=
  ⟨address u key x,(τ x.1 x.2).val⟩

theorem slot_order (τ : perVertex A C k key u s q h) :
    concatenate A C k key (atWord A C k key u τ) =
      (positions u d).map (atSlot A C k key u τ) := by
  rw [positions,List.map_flatMap,concatenate]
  simp only [List.map_map]
  rfl

theorem incoming_keys (τ : perVertex A C k key u s q h) :
    (concatenate A C k key (atWord A C k key u τ)).map Sigma.fst = incoming u key := by
  rw [slot_order,List.map_map]
  rfl

theorem packed_word (ok : (incoming u key).Nodup) (τ : perVertex A C k key u s q h) :
    concatenate A C k key (atWord A C k key u τ) =
      word A C k (combined u key ok)
        (forget A C k (combined u key ok) (packed A C k key u ok s q h τ)) := by
  rw [slot_order,word]
  change _ = (List.finRange _).map (atSlot A C k key u τ ∘ (positions u d).get)
  rw [← List.map_map,List.map_get_finRange]

end
end XuGap.ConnectedGas
#print axioms XuGap.ConnectedGas.perVertex
#print axioms XuGap.ConnectedGas.atWord
#print axioms XuGap.ConnectedGas.packed
#print axioms XuGap.ConnectedGas.atSlot
#print axioms XuGap.ConnectedGas.slot_order
#print axioms XuGap.ConnectedGas.incoming_keys
#print axioms XuGap.ConnectedGas.packed_word
