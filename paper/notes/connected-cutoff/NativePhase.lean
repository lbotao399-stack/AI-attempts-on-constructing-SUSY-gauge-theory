import YM.CF.Spire.Elys

/-! The adjoint SU(2) pairing is independent of the auxiliary unit vector.
Consequently all phase compensators in the bare sea vanish exactly. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8000
noncomputable section
namespace Paper.ConnectedCutoff

open YM YM.CF YM.Lattice
open YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.CF.Dial YM.CF.Phase
open YM.CF.Tulip YM.CF.Rush YM.CF.Peaks YM.CF.Paige YM.CF.Brace YM.CF.Spire
open YM.CF.Scroll YM.CF.Drapes YM.CF.Fir YM.CF.Tenant
open scoped Matrix.Norms.L2Operator Matrix BigOperators InnerProductSpace
attribute [local instance] opCStarAlgebra

variable {N m B : Side} {j l n : ℕ}

lemma post_couple_eq (U : Bkg (More N)) (x y z w : Stun N) :
    post (couple U x y) = post (couple U z w) := by
  rfl

lemma openC_eq (M : Tulip.Male) (U : Bkg (More N)) (x y z w : Stun N) :
    openC j l M U x y = openC j l M U z w := by
  unfold openC
  rw [post_couple_eq U x y z w]

lemma lick_zero (M : Tulip.Male) (U : Skin m B) (X Y : Sheen m B) :
    lick j l n M m B U X Y = 0 := by
  unfold lick hero
  apply sub_eq_zero.mpr
  unfold antler torque
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold facePay
  exact openC_eq M U _ _ _ _

lemma tread_zero (M : Tulip.Male) (h : Bars m B N) :
    tread m B j l n M N h = 0 := by
  unfold Bars at h
  subst N
  rw [tread_at]
  funext U X Y
  exact lick_zero M U X Y

variable {L : Side} {o : Odd L.val} {Y : Pricing j L o (Vault.Thread j)} {e : ℝ}
variable (P : Grasp Y B e) (M : Tulip.Male)

lemma cost_zero (m : Side) : P.cost m M = 0 := by
  unfold Grasp.cost
  exact tread_zero M _

lemma song_zero (U : Skin m B) (X : Sheen m B) :
    song m B (P.cost m M) U X = 0 := by
  rw [cost_zero]
  simp [song, herald]

lemma hum_zero (U : Skin m B) (X : Sheen m B) :
    hum m B (P.cost m M) U X = 0 := by
  simp [hum, song_zero, payZ, cSignX]

lemma candle_zero (U : Skin m B) : candle m B (P.cost m M) U = 0 := by
  simp [candle, hum_zero, song_zero, Spire.zen]

lemma changeM_eq_sized (U : Skin m B) :
    changeM P U M = sized (filled (spar j M U) (spotC (uniqueR (CSide m B)))) := by
  rw [changeM, candle_zero, neg_zero, Complex.exp_zero, one_smul,
    chant, rootsD, song_zero, neg_zero, Complex.exp_zero, one_smul]
  rfl

end Paper.ConnectedCutoff
