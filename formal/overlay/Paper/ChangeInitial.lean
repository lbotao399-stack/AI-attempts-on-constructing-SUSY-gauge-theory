import Paper.ConeWord
import Paper.FramePhase
import YM.CF.Spire.Elys

/-! # The actual initial vector and both phase averages

The finite size and the bounds on slow frames are the hypotheses
of the same Grasp and Pearl that enter the bare flow. -/

namespace Paper.Occupied
open Matrix YM.CF YM.CF.Lat YM.CF.SU YM.CF.Fock YM.CF.Index.Section
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
attribute [local instance] opCStarAlgebra
noncomputable section
variable {N : ℕ+}

open YM.CF.Tulip YM.CF.Dial YM.CF.Cube YM.CF.Phase YM.CF.Paige
open YM.CF.Spire YM.CF.Brace YM.CF.Drapes YM.CF.Peaks YM.CF.Scroll YM.CF.Vault

variable {L m B : ℕ+} {j : ℕ} {o : Odd L.val} {Y : Pricing j L o (Thread j)}
    {e : ℝ} {P : Grasp Y B e} (K : Pearl P) (k : P.roundZ ≤ (CSide m B).val)
include K k

/-- The average over rotations, translations and conjugation vanishes term by term. -/
theorem hum_zero (M : Male) (U : Skin m B) (g : Guard U e) (x : Stun (CSide m B))
    (t : Slow U (hook x) K.q) :
    hum m B (P.cost m M) U x = 0 := by
  unfold hum
  rw [Finset.sum_eq_zero,mul_zero]
  intro i _
  have a : Guard (flashA i U) e := keepC (xtra i.charge) (castX i) _ _ g
  have b : Slow (flashA i U) (hook (fireA i x)) K.q :=
    swayX (xtra i.charge) (castX i) U x K.q t
  rw [song_zero (P.couture k M) K.ample P.baseY.1 K.wide (K.roof.trans P.small)
    (truckW (K.tick m) P.p P.small) _ a _ b]
  unfold payZ
  cases wageZ i <;> simp [cSignX]

theorem candle_zero (M : Male) (U : Skin m B) (g : Guard U e) :
    candle m B (P.cost m M) U = 0 := by
  let X := starfish m B U (cue_from U).choose
  have w := starK K.ample P.baseY.1 g (cue_from U).choose_spec
  have t : Slow U (hook X) K.q := fun i l => (w i l).trans_le K.wide
  change zen (hum m B (P.cost m M) U X - song m B (P.cost m M) U X) = 0
  rw [hum_zero K k M U g X t,song_zero (P.couture k M) K.ample P.baseY.1 K.wide
    (K.roof.trans P.small) (truckW (K.tick m) P.p P.small) _ g _ t]
  simp [zen]

/-- At any scale the two explicit phase averages drop out for the adjoint pairing. -/
theorem change_sized (M : Male) (U : Skin m B) (g : Guard U e) (x : Stun (CSide m B)) :
    changeM P U M = sized (coneP j M U x) := by
  rw [changeM,candle_zero K k M U g,neg_zero,Complex.exp_zero,one_smul]
  exact chant_eq (P.couture k M) K.ample P.baseY.1 K.wide (K.roof.trans P.small)
    (truckW (K.tick m) P.p P.small) _ g x

/-- For the Wilson band the unnormalized occupied vector already has norm one. -/
theorem change_initial (M : Male) (a : M.val = 1) (U : Skin m B) (g : Guard U e)
    (x : Stun (CSide m B)) :
    changeM P U M = coneP j M U x := by
  have t := (cone_vacuum j M a U (plaq_lens P.baseY g) x).1
  rw [change_sized K k M U g x,sized,t,Complex.ofReal_one,inv_one,one_smul]

/-- The two orderings with the flow's actual initial state and the target seam. -/
theorem change_word (M : Male) (a : M.val = 1) (U : GaugeField (CSide m B * 2))
    (g : Guard (fun z => toE (U z)) e) (A : Grassmann (CSide m B)) :
    inner ℂ (mateK (CSide m B)) (acts (sourceOperator A)
      (changeM P (fun z => toE (U z)) M)) * massIntegral (CSide m B) =
      berezin (gaussian (onSpin chargeConj * overlap (opposite (CSide m B))
        (fermionLinks U)) * A) := by
  let V := fun z => toE (U z)
  let x := starfish m B V (cue_from V).choose
  have t := (same_band (links V)).mp (plaq_lens P.baseY g)
  have f : (fun z => ofE (links V z)) = fermionLinks U := links_is U
  rw [f] at t
  rw [change_initial K k M a V g x]
  exact fine_word j M a U t x A

theorem change_vacuum (M : Male) (a : M.val = 1) (U : GaugeField (CSide m B * 2))
    (g : Guard (fun z => toE (U z)) e) :
    ‖changeM P (fun z => toE (U z)) M‖ = 1 ∧
    inner ℂ (mateK (CSide m B)) (changeM P (fun z => toE (U z)) M) =
      gluinoIntegral (opposite (CSide m B)) (fermionLinks U) 0 0 := by
  let V := fun z => toE (U z)
  let x := starfish m B V (cue_from V).choose
  have t := (same_band (links V)).mp (plaq_lens P.baseY g)
  have f : (fun z => ofE (links V z)) = fermionLinks U := links_is U
  rw [f] at t
  rw [change_initial K k M a V g x]
  obtain ⟨h,v⟩ := cone_vacuum j M a V (plaq_lens P.baseY g) x
  rw [f,seam_mass _ (opposite _) _ t] at v
  exact ⟨h,v⟩

end
end Paper.Occupied
