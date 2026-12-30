import Recovered.Primitive

/-! Use the joint cost of the first two degrees without assuming a cancellation at degree zero. -/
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

theorem combined_degrees (hq : 0 ≤ q) (hw : 0 ≤ w)
    (f : priced q (coarseOutput H U Q D) b)
    (t : edges T (w*q)) :
    priced q (degreeOne H U Q D T) (b+w) ∧
    edges ((coarseOutput H U Q D).c1 + T + (coarseOutput H U Q D).c2) ((b+w)*q) := by
  rcases f with ⟨i,j,k,hi,hj,hk,e,_,x,y⟩
  constructor
  · refine ⟨0,j,w,le_rfl,hj,hw,by linarith only [hi,hk,e],edges_zero,?_,t⟩
    rw [degreeOne,broad_first]
    exact x
  apply widen (edges_add (edges_add x t) y)
  calc
    _ = (j+w+k)*q := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hi,e]) hq

theorem unprojected_bound (hq : 0 ≤ q) (hq' : q ≤ 1) (hw : 0 ≤ w)
    (h : priced q H a) (f : priced q (coarseOutput H U Q D) b)
    (t : edges T (w*q)) :
    edges (rawOutput H U Q D T) (rawPrice a b w * q) := by
  obtain ⟨u,v⟩ := combined_degrees hq hw f t
  have y := price_triple hq hq' (price_sub (price_one _) h) u h
  have g := (price_components hq y).2.2
  have eq : rawOutput H U Q D T =
      ((coarseOutput H U Q D).c1 + T + (coarseOutput H U Q D).c2) -
        (lowerOutput H (degreeOne H U Q D T)).c2 := by
    rw [rawOutput,broad_first,second,unmatched,sub]
    exact (add_sub_assoc _ _ _).symm
  rw [eq,rawPrice,add_mul]
  exact edges_sub v g

theorem generated_unprojected (hq : 0 ≤ q) (hq' : q ≤ 1) (he : 0 ≤ e) (hw : 0 ≤ w)
    (x : priced q H a) (y : priced q U b) (z : priced q Z c)
    (u : priced q D d) (p : edges L e) (t : edges T (w*q)) :
    edges (rawOutput H U (inverseJet Z L) D T) (generatedPrice a b c d e w * q) := by
  have h := price_inverse hq he z p
  have c' := price_pos z
  have g : inversePrice q c e ≤ inversePrice 1 c e := by
    unfold inversePrice
    gcongr
  exact unprojected_bound hq hq' hw x (price_coarse hq hq' x y (price_up h g) u) t

#print axioms XuGap.MagneticGrid.Recovered.combined_degrees
#print axioms XuGap.MagneticGrid.Recovered.unprojected_bound
#print axioms XuGap.MagneticGrid.Recovered.generated_unprojected

end XuGap.MagneticGrid.Recovered
end
