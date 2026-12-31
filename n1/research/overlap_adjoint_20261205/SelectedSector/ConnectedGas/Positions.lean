import ConnectedGas.Concatenate

/-! Enumerate every input slot in its original order, retaining the occurrence even when two vertices carry the same index. -/
namespace XuGap.ConnectedGas
noncomputable section
open scoped BigOperators

variable {I : Type} {n N : ℕ} {d : I → ℕ} (u : Fin n → I)

abbrev position (d : I → ℕ) := Σ i : Fin n, Fin (d (u i))

def positions (d : I → ℕ) : List (position u d) :=
  (List.finRange n).flatMap (fun i =>
    (List.finRange (d (u i))).map (Sigma.mk i))

theorem distinct_positions (d : I → ℕ) : (positions u d).Nodup := by
  rw [positions,List.nodup_flatMap]
  refine ⟨fun i _ => List.Nodup.map (fun x y h => by simpa using h)
    (List.nodup_finRange _),?_⟩
  refine (List.nodup_finRange n).pairwise_of_forall_ne fun i _ j _ ne => ?_
  change List.Disjoint ((List.finRange (d (u i))).map (Sigma.mk i) : List (position u d))
    ((List.finRange (d (u j))).map (Sigma.mk j))
  intro x hx hy
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨w,_,e⟩ := List.mem_map.mp hy
  exact ne (congrArg Sigma.fst e.symm)

theorem every_position (x : position u d) : x ∈ positions u d :=
  List.mem_flatMap.mpr ⟨x.1,List.mem_finRange _,List.mem_map.mpr
    ⟨x.2,List.mem_finRange _,rfl⟩⟩

def enumerate (d : I → ℕ) : Fin (positions u d).length ≃ position u d :=
  Equiv.ofBijective (positions u d).get
    ⟨fun _ _ e => (distinct_positions u d).get_inj_iff.mp e,
      fun x => List.mem_iff_get.mp (every_position u x)⟩

variable (key : ∀ i, Fin (d i) ↪ Fin N)

def address (x : position u d) := key (u x.1) x.2

def incoming := (positions u d).map (address u key)

def combined (ok : (incoming u key).Nodup) : Fin (positions u d).length ↪ Fin N :=
  ⟨fun i => address u key (enumerate u d i), fun _ _ eq =>
    (enumerate u d).injective ((List.nodup_map_iff_inj_on (distinct_positions u d)).mp ok
      _ (every_position u _) _ (every_position u _) eq)⟩

theorem combined_order (ok : (incoming u key).Nodup) :
    (List.finRange _).map (combined u key ok) = incoming u key := by
  change (List.finRange _).map (address u key ∘ (positions u d).get) = _
  rw [← List.map_map,List.map_get_finRange]
  rfl

end
end XuGap.ConnectedGas
#print axioms XuGap.ConnectedGas.position
#print axioms XuGap.ConnectedGas.positions
#print axioms XuGap.ConnectedGas.distinct_positions
#print axioms XuGap.ConnectedGas.every_position
#print axioms XuGap.ConnectedGas.enumerate
#print axioms XuGap.ConnectedGas.address
#print axioms XuGap.ConnectedGas.incoming
#print axioms XuGap.ConnectedGas.combined
#print axioms XuGap.ConnectedGas.combined_order
