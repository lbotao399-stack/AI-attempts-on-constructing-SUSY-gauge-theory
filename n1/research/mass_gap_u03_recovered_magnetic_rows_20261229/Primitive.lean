import Recovered.Inverse
import Recovered.Correction

/-! A single original graph from the primitive curvature coefficients and the inverse at degree zero. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualStationaryGeneratedJets948
open XuGap.ActualStationaryTwoPhaseReality948
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℂ
local notation "Jt" => Jet (R := Mat)
variable {X Y U V H D Q Z : Jet (R := Matrix I I ℂ)} {a b c d e q : ℝ}
open XuGap.ActualNativeQuaternionicMatrix XuGap.ActualStationaryJetReality948
variable {T J L : Matrix I I ℂ} {w : ℝ}

def rawPrice (a b t : ℝ) := (b+t) + (1+a)*(b+t)*a

theorem raw_estimate (hq : 0 ≤ q) (ht : 0 ≤ w)
    (hp : mul H H = H) (h₀ : (coarseOutput H U Q D).c0 = 0)
    (h : priced q H a) (f : priced q (coarseOutput H U Q D) b)
    (t : edges T (w*q)) :
    edges (rawOutput H U Q D T) (rawPrice a b w * q) := by
  have ha := price_pos h
  have hb := price_pos f
  have x := (price_components hq h).1
  obtain ⟨_,u,v⟩ := price_components hq f
  have y := edges_mul (by positivity) (by positivity)
    (edges_sub edges_one x) (edges_sub v t)
  rw [corrected_raw T hp h₀]
  have z := edges_mul (by positivity) ha y x
  exact widen (edges_add (edges_add u t) z) (le_of_eq (by unfold rawPrice; ring))

def generatedPrice (a b c d e t : ℝ) :=
  rawPrice a (coarsePrice a b (inversePrice 1 c e) d) t

theorem generated_bound (hq : 0 ≤ q) (hq' : q ≤ 1) (he : 0 ≤ e) (hw : 0 ≤ w)
    (hp : mul H H = H) (h₀ : (coarseOutput H U (inverseJet Z L) D).c0 = 0)
    (x : priced q H a) (y : priced q U b) (z : priced q Z c)
    (u : priced q D d) (p : edges L e) (t : edges T (w*q)) :
    edges (rawOutput H U (inverseJet Z L) D T) (generatedPrice a b c d e w * q) := by
  have h := price_inverse hq he z p
  have c' := price_pos z
  have g : inversePrice q c e ≤ inversePrice 1 c e := by
    unfold inversePrice
    gcongr
  exact raw_estimate hq hw hp h₀ x (price_coarse hq hq' x y (price_up h g) u) t

theorem raw_real (h : realJet J H) (u : realJet J U) (v : realJet J Q)
    (d : realJet J D) (t : jReal J T) :
    jReal J (rawOutput H U Q D T) := by
  obtain ⟨x,y⟩ := real_two_phase _ _ _ _ _ _ t h u v d
  exact jReal_add _ _ _ (jReal_add _ _ _ x t) y

theorem primitive_real (h : realJet J H) (u : realJet J U) (v : realJet J Z)
    (d : realJet J D) (t : jReal J T)
    (r : Z.c0*L = 1) (l : L*Z.c0 = 1) :
    jReal J (rawOutput H U (inverseJet Z L) D T) :=
  raw_real h u (real_inverse J Z _ v (inverse_right r) l) d t

#print axioms XuGap.MagneticGrid.Recovered.rawPrice
#print axioms XuGap.MagneticGrid.Recovered.raw_estimate
#print axioms XuGap.MagneticGrid.Recovered.generatedPrice
#print axioms XuGap.MagneticGrid.Recovered.generated_bound
#print axioms XuGap.MagneticGrid.Recovered.raw_real
#print axioms XuGap.MagneticGrid.Recovered.primitive_real

end XuGap.MagneticGrid.Recovered
end
