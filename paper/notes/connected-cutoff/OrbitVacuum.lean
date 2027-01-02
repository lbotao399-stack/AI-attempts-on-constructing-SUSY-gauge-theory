import OrbitEvolve

/-! # The empty marked vector is exactly the native bare vector -/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.Wilson MeasureTheory
open YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.CF.Dial YM.CF.Phase
open YM.CF.Tulip YM.CF.Rush YM.CF.Peaks YM.CF.Paige YM.CF.Brace YM.CF.Spire
open YM.CF.Scroll YM.CF.Drapes YM.CF.Fir YM.CF.Tenant YM.CF.Skye YM.CF.Scree
open ConnectedCutoff
open scoped Matrix.Norms.L2Operator Matrix InnerProductSpace
noncomputable section
attribute [local instance] opCStarAlgebra componentOrder

theorem pailEquiv_inner {n m : Type*} [LinearOrder n] [LinearOrder m] [Fintype n] [Fintype m]
    (e : n ≃ m) (x y : Wave m) :
    inner ℂ (pailL e.toEmbedding ∅ x) (pailL e.toEmbedding ∅ y) = inner ℂ x y := by
  have hd : Module.finrank ℂ (Wave n) = Module.finrank ℂ (Wave m) := by
    simp [Wave,Ket,Fintype.card_congr e]
  have hs : Function.Surjective (hoist e.toEmbedding ∅) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
      (f:=(hoist e.toEmbedding ∅).toLinearMap)).mp
        (Function.LeftInverse.injective (g:=pailL e.toEmbedding ∅) (pourL _ _ (shelfG e)))
  obtain ⟨a,rfl⟩ := hs x
  obtain ⟨b,rfl⟩ := hs y
  rw [pourL _ _ (shelfG e),pourL _ _ (shelfG e),sigh _ _ (shelfG e)]

variable {N a B L : Side} {j : ℕ}
variable {o : Odd L.val} {Y : Pricing j L o (Vault.Thread j)} {δ : ℝ}

theorem coordinates_inner (c d : Site N) (x y : Wave (Single N)) :
    inner ℂ (coordinates c d x) (coordinates c d y) = inner ℂ x y := by
  unfold coordinates returnWave unseam
  rw [pailEquiv_inner]
  erw [act_unit_inner (star (quantU (rotate (slotEquiv N) (colour N)
    (colour_co N)))),act_unit_inner,pailEquiv_inner]

theorem mark_one (c d : Site N) (v : Wave (Single N)) :
    mark c d 1 v = v := by
  apply ext_inner_left ℂ
  intro u
  rw [mark_inner,map_one,act_one,coordinates_inner]

theorem orbitMark_one (P : Grasp Y B δ) (clip : RG.Clip) (β t : ℝ) (u : Orbit (mid a B)) :
    orbitMark P clip β (fun _ => 1) t u = bareVector P clip β t u.1 := by
  rw [orbitMark,initialMark,mark_one]
  rfl

end
end Paper.Occupied
