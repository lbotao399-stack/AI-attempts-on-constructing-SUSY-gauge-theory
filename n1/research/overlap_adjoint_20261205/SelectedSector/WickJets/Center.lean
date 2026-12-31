import WickJets.List

/-! Recover the original rows at the evaluation point, including all send and receiving tests, before any estimate. -/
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

theorem open_center [DecidableEq Y] (y : Y) (t : label A C k i) :
    openRead (varying A V u) (varying C P u) k z i y t = openRead A C k z i y t := by
  rcases t with t|(⟨j,p⟩|p)
  · exact congrArg (fun B => layer B z t.val) (V i y).at_center
  · simp only [openRead,Sum.elim]
    split
    · exact (V i j).original z p.val
    · rfl
  · rfl

theorem pair_center (t : label A C k i) (r : label A C k j) :
    pairRead (varying A V u) (varying C P u) k z i j t r = pairRead A C k z i j t r := by
  rcases t with t|(p|⟨l,p⟩)
  · change (if shortTag A C k r = some t then layer ((P i j).atField u) z t.val else 0) =
      (if shortTag A C k r = some t then layer (C.get i j) z t.val else 0)
    rw [(P i j).at_center]
  · rfl
  · change (if j = l ∧ shortTag A C k r = some 0 then (P i l).value z p.val u else 0) =
      (if j = l ∧ shortTag A C k r = some 0 then (C.get i l).value z p.val else 0)
    rw [(P i l).original]

open PhysicalKeys ActualExteriorCoefficientRead851

theorem read_center [Fintype Y] [LinearOrder Y] (h : ℝ)
    (key : Fin n ↪ Fin N) (τ : assignment A C k key) (t : Finset Y) :
    reading (varying A V u) (varying C P u) k key h τ z t = reading A C k key h τ z t := by
  have op : outgoing (varying A V u) (varying C P u) k key τ z = outgoing A C k key τ z :=
    funext fun i => funext fun y => open_center A C k V P (key i) z y _
  have pr : PhysicalKeys.paired (varying A V u) (varying C P u) k key τ z =
      PhysicalKeys.paired A C k key τ z :=
    funext fun i => funext fun j => pair_center A C k V P (key i) (key j) z _ _
  rw [reading,PhysicalKeys.table,op,pr]
  rfl

theorem list_center [Fintype Y] [LinearOrder Y] (hh : 0 < h) (l : List (letter A C k))
    (t : Finset Y) :
    actualOutputCoefficient t (reduced (varying A V u) (varying C P u) k h z l) =
      actualOutputCoefficient t (reduced A C k h z l) := by
  by_cases ok : admissible A C k l
  · obtain ⟨e,τ,eq⟩ := ConnectedGas.list_keys A C k l ok
    have ok' : admissible A C k (word A C k e τ) := eq ▸ ok
    rw [eq,reduced_word A C k V P z u hh e τ ok',read_center,reduced,if_pos ok',state_read _ _ _ _ hh]
  · rw [rejected A C k V P z u l ok,reduced,if_neg ok,map_zero]

end
end XuGap.WickJets
#print axioms XuGap.WickJets.open_center
#print axioms XuGap.WickJets.pair_center
#print axioms XuGap.WickJets.read_center
#print axioms XuGap.WickJets.list_center
