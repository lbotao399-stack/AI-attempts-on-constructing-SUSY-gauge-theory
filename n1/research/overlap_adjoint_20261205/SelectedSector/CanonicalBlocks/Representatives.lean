import CanonicalBlocks.Reduction

/-! The unique signed occurrences of each nonzero reduced word lift injectively to their least raw positions. Supports of the other positions remain external to this map. -/
namespace XuGap.CanonicalBlocks
noncomputable section
open scoped BigOperators
open PhysicalKeys

variable {F : Type} [DecidableEq F]
    (w : List (F × Bool)) {u : ℂ × List (F × Bool)} (h : u ∈ reduce w)

theorem first_at (t : F × Bool) (ht : t ∈ w) :
    ∃ i : Fin w.length, w.get i = t ∧ ∀ m : Fin w.length, w.get m = t → i ≤ m := by
  let v := Finset.univ.filter (fun i => w.get i = t)
  obtain ⟨i,eq⟩ := List.mem_iff_get.mp ht
  have ne : v.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,eq⟩⟩
  exact ⟨v.min' ne,(Finset.mem_filter.mp (Finset.min'_mem v ne)).2,
    fun m e => Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ m,e⟩)⟩

include h in
theorem first_positions :
    ∃ key : Fin u.2.length ↪ Fin w.length,
      (∀ i, w.get (key i) = u.2.get i) ∧
      (∀ i m, w.get m = u.2.get i → key i ≤ m) := by
  obtain ⟨sub,nd⟩ := retained _ w h
  have f (i : Fin u.2.length) :=
    first_at w (u.2.get i) (sub (u.2.get_mem i))
  choose k hk least using f
  have inj : Function.Injective k := by
    intro i y e
    exact nd.get_inj_iff.mp ((hk i).symm.trans ((congrArg w.get e).trans (hk y)))
  exact ⟨⟨k,inj⟩,hk,least⟩

include h in
theorem no_repetition {S : Type} (j : F × Bool ↪ S) : (u.2.map j).Nodup :=
  List.Nodup.map j.injective (retained _ w h).2

include h in
theorem shorter : u.2.length ≤ w.length := by
  obtain ⟨e,_⟩ := first_positions w h
  simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding e

end
end XuGap.CanonicalBlocks
#print axioms XuGap.CanonicalBlocks.first_at
#print axioms XuGap.CanonicalBlocks.first_positions
#print axioms XuGap.CanonicalBlocks.no_repetition
#print axioms XuGap.CanonicalBlocks.shorter
