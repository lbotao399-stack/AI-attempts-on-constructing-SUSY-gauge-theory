import Cutoff.Oriented
import YM.CF.Paige.Grasp
import YM.CF.Spire.Elys
import YM.CF.Scree.Locus
import Cutoff.Frame
import Paper.Step03
import YM.Wilson.Law

/-! # The integration path has no dependence on the auxiliary field -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

open YM.Lattice YM.CF.Lat YM.CF.Tulip YM.CF.Dial YM.CF.Cube YM.CF.Brace YM.CF.Paige
open YM.CF.Phase YM.CF.Peaks
variable {m B L : Side} {j : ℕ}

lemma torque_equal (l n : ℕ) (M : Male) (U : Skin m B)
    (s t : ArrayF m) (x y : Sheen m B) (p q : Sq) :
    torque j l n M m B U s x p = torque j l n M m B U t y q := by
  unfold torque
  exact sum_congr rfl fun _ _ => independent _ _ _ _ _ _ _ _

lemma lick_zero (l n : ℕ) (M : Male) (U : Skin m B) (x y : Sheen m B) :
    lick j l n M m B U x y = 0 := by
  unfold lick hero antler
  exact sub_eq_zero.mpr (torque_equal ..)

lemma tread_zero (l n : ℕ) (M : Male) (N : Side) (h : Bars m B N) :
    tread m B j l n M N h = 0 := by
  unfold Bars at h
  subst N
  funext U x y
  exact lick_zero l n M U x y

variable {ho : Odd L.val} {T : Script Male} {Y : Pricing j L ho T} {e : ℝ}

theorem cost_zero (P : Grasp Y B e) (M : Male) :
    P.cost m M = 0 := tread_zero ..

end Paper.CutComparison
end

/-! ## The averaged compensator and the chosen vector -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

open YM.Lattice YM.CF.Lat YM.CF.Tulip YM.CF.Dial YM.CF.Cube YM.CF.Brace YM.CF.Paige
open YM.CF.Phase YM.CF.Peaks YM.CF.Spire YM.CF.Vault
variable {m B L : Side} {j : ℕ} {ho : Odd L.val} {Y : Pricing j L ho (Thread j)} {e : ℝ}

lemma song_zero (U : Skin m B) (x : Sheen m B) :
    song m B 0 U x = 0 := by
  simp [song,herald]

lemma hum_zero (U : Skin m B) (x : Sheen m B) :
    hum m B 0 U x = 0 := by
  have w (S : Sweep (CSide m B)) : payZ S 0 = 0 := by
    unfold payZ
    cases wageZ S <;> simp [Scroll.cSignX]
  simp only [hum,song_zero,w,sum_const_zero,mul_zero]

lemma candle_zero (U : Skin m B) : candle m B 0 U = 0 := by
  simp [candle,hum_zero,song_zero,zen]

theorem corrected_vector (P : Grasp Y B e) (M : Male) (U : Skin m B) (x : Sheen m B) :
    changeM P U M = sized (coneP j M U x) := by
  rw [changeM,cost_zero,candle_zero,neg_zero,Complex.exp_zero,one_smul,chant,rootsD,
    song_zero,neg_zero,Complex.exp_zero,one_smul]
  rfl

end Paper.CutComparison
end

/-! ## The bare quadratic correction vanishes -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

open YM.Lattice YM.CF.Lat YM.CF.Tulip YM.CF.Dial YM.CF.Cube YM.CF.Brace YM.CF.Paige
open YM.CF.Phase YM.CF.Peaks YM.CF.Spire YM.CF.Vault YM.CF.Scree
open YM.CF.Nacre YM.CF.Laic

variable {m B L N : Side} {j : ℕ} {ho : Odd L.val} {Y : Pricing j L ho (Thread j)} {e : ℝ}

lemma no_color (k : ℕ) : colorX (0:Font.Toy k N) = 0 := by
  have h : cavil (0:Font.Toy k N) = 0 := by
    have a (u v : HopK N) (x : Font.Trip k N) (C : Fin k → SU.group.Color) :
        Nacre.halo (0:Font.Toy k N) u v x C = 0 := by ext i j; rfl
    funext V
    ext i l
    simp [cavil,mold,a]
  funext U
  simp [colorX,h,sumU,foil]

lemma no_second {n : Type*} [Fintype n] [LinearOrder n] : dg (0:Op n) = 0 := by
  simpa using dg_scale (0:Op n) 0

theorem bare_vector (P : Grasp Y B e) (M : Male) (U : Skin m B) :
    relV P ⟨M,⟨0,0⟩,0⟩ U = changeM P U M := by
  unfold relV Aim.den Kennel.capT
  dsimp only
  rw [no_color,no_color,zero_add,Pi.zero_apply,mul_zero,zero_mul,
    no_second,NormedSpace.exp_zero,act_one]

end Paper.CutComparison
end

/-! ## The signed Pfaffian is the coefficient of the chosen bare flow vector -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

open YM.Lattice YM.CF.Lat YM.CF.Tulip YM.CF.Dial YM.CF.Cube YM.CF.Brace YM.CF.Paige
open YM.CF.Phase YM.CF.Peaks YM.CF.Spire YM.CF.Vault YM.CF.Scree
variable {m B L : Side} {j : ℕ} {ho : Odd L.val} {Y : Pricing j L ho (Thread j)} {e : ℝ}
variable (P : Grasp Y B e) (M : Male) (a : M.val = 1)
  (U : GaugeField (CSide m B * 2)) (h : Regular (fermionLinks U))
include a h

theorem flow_coefficient (k : Lattice (CSide m B)) :
    gluinoIntegral k (fermionLinks U) 0 0 =
      beamZ (CSide m B) (changeM P (fun i => toE (U i)) M) := by
  let V : Skin m B := fun i => toE (U i)
  let x := starfish m B V (cue_from V).choose
  have w := (cone_sea j M a U h x).2
  rw [corrected_vector P M V x,sized,w,Complex.ofReal_one,inv_one,one_smul]
  exact oriented k j M a U h x

theorem flow_normalization (k : Lattice (CSide m B)) :
    berezin (gaussian (onSpin chargeConj * overlap k (fermionLinks U))) =
      beamZ (CSide m B) (relV P ⟨M,⟨0,0⟩,0⟩ (fun i => toE (U i))) * massIntegral (CSide m B) := by
  rw [bare_vector,← flow_coefficient P M a U h k,← massless,gluino_berezin k _ h]

end Paper.CutComparison
end

/-! ## The two presentations of normalized product Haar measure -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

open YM YM.Wilson YM.CF.SU

theorem continuous_link : Continuous toE := by
  let f (g : SU2) : UNI F := ⟨g.val,(mem_specialUnitaryGroup_iff.mp g.property).1⟩
  have c : Continuous f := continuous_subtype_val.subtype_mk _
  exact c.subtype_mk _

theorem continuous_back : Continuous ofE := SU.fund_cont.subtype_mk _

theorem one_link : MeasurePreserving toE haar SU.group.probHaar :=
  MonoidHom.measurePreserving continuous_link (fun g => ⟨ofE g,rfl⟩)
    (by rw [measure_univ,measure_univ])

def linkEquiv : SU2 ≃ᵐ E where
  toFun := toE
  invFun := ofE
  left_inv := of_to
  right_inv _ := rfl
  measurable_toFun := continuous_link.measurable
  measurable_invFun := continuous_back.measurable

def configuration (N : ℕ+) : GaugeField N ≃ᵐ Config SU.group N :=
  MeasurableEquiv.piCongrRight fun _ => linkEquiv

lemma configuration_apply {N : ℕ+} (U : GaugeField N) :
    configuration N U = fun e => toE (U e) := rfl

theorem product_haar (N : ℕ+) :
    MeasurePreserving (configuration N) (gaugeMeasure N) (prior SU.group N) :=
  measurePreserving_pi (fun _ => haar) (fun _ => SU.group.probHaar)
    (f:=fun _ => toE) (fun _ => one_link)

theorem prior_integral (N : ℕ+) (f : Config SU.group N → ℂ) :
    (∫ V, f V ∂prior SU.group N) =
      ∫ U, f (fun i => toE (U i)) ∂gaugeMeasure N :=
  ((product_haar N).integral_comp' f).symm

end Paper.CutComparison
end
