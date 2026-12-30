import SignedChangeFrame

/-!
# The ball about a diagonal entry and the shortest lift
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativeTorusWeight (Site)
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualNativeTorusLift (Torus)
open XuGap.ActualNativePhysicalSignDefect
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 170000
variable {m L : ℕ} {I J K : Type} {a b δ : ℝ}

open XuGap.ActualNativeTorusWeight
open XuGap.ActualNativePhysicalSignSize
open XuGap.ActualNativePhysicalSignMatrix
open XuGap.ActualNativeColorMatrix
open XuGap.ActualNativeQColor (COp QColor QColor_summable)
open XuGap.ActualNativeSpinColorLift
open XuGap.ActualMagneticSignedPaths (Step stepVector)
open XuGap.ActualMagneticPathTransport (displacement)
open XuGap.ActualNativeAxisOrder
open XuGap.ActualStationaryDeckCharacterPath948
open XuGap.ActualStationaryDeckCharacterDefect948
variable {n : ℕ} [NeZero n]
open XuGap.ActualStationaryDeckCharacter948
variable {χ χ' : Fin 4 → ℂ}

def ballHeight (a R : ℝ) (c x : Site n) := max 0 (a*(R-torusNatDist n c x))

theorem ballHeight_height (ha : 0 ≤ a) (R : ℝ) (c : Site n) :
    Height n a (ballHeight a R c) := by
  refine ⟨fun _ => le_max_left _ _,fun x y => max_le ?_ ?_⟩
  · exact add_nonneg (by positivity) (le_max_left _ _)
  · have ht : (torusNatDist n c y:ℝ) ≤ torusNatDist n c x + (torusNatDist n x y:ℝ) :=
      by exact_mod_cast torusNatDist_triangle n c x y
    have hm : a * (R - torusNatDist n c y) ≤ ballHeight a R c y := le_max_right _ _
    linarith [mul_le_mul_of_nonneg_left ht ha]

theorem ballHeight_center (ha : 0 ≤ a) {R : ℝ} (hR : 0 ≤ R) (c : Site n) :
    ballHeight a R c c = a*R := by
  have h : torusNatDist n c c = 0 :=
    Nat.eq_zero_of_le_zero (by simpa [indexNatLength] using torusNatDist_le n c c 0 (torusShift_zero n c))
  simp only [ballHeight,h,Nat.cast_zero,sub_zero,max_eq_right (mul_nonneg ha hR)]

theorem ballHeight_short (ha : 0 ≤ a) {R : ℝ} (c x : Site n) (r : Index)
    (h : a*indexLength r < ballHeight a R c x + ballHeight a R c (torusShift n x r)) :
    (torusNatDist n c x:ℝ) + indexLength r + torusNatDist n c (torusShift n x r) < 2*R := by
  let y := torusShift n x r
  have hx : 0 < a*(R-torusNatDist n c x) := by
    apply lt_of_not_ge
    intro he
    have he' : ballHeight a R c x = 0 := max_eq_left he
    have hh := (ballHeight_height ha R c).move y x
    rw [torusNatDist_symm n y x,he',add_zero] at hh
    have hs : (torusNatDist n x y:ℝ) ≤ indexLength r := by
      rw [←indexNatLength_cast]
      exact_mod_cast torusNatDist_le n x y r rfl
    rw [he',zero_add] at h
    exact (not_le.mpr h) (hh.trans (mul_le_mul_of_nonneg_left hs ha))
  have hy : 0 < a*(R-torusNatDist n c y) := by
    apply lt_of_not_ge
    intro he
    have he' : ballHeight a R c (torusShift n x r) = 0 := max_eq_left he
    have hh := (ballHeight_height ha R c).along ha x r
    rw [he',add_zero] at h hh
    exact (not_le.mpr h) hh
  rw [ballHeight,ballHeight,max_eq_right hx.le,max_eq_right hy.le] at h
  apply lt_of_mul_lt_mul_left _ ha
  linarith

def rootLift (c x : Site n) : Index := (torusNatDist_spec n c x).choose

theorem rootLift_end (c x : Site n) : torusShift n c (rootLift c x) = x :=
  (torusNatDist_spec n c x).choose_spec.1

theorem rootLift_length (c x : Site n) : indexLength (rootLift c x) = torusNatDist n c x := by
  rw [←indexNatLength_cast]
  exact congrArg Nat.cast (torusNatDist_spec n c x).choose_spec.2

omit [NeZero n] in
theorem short_unique (c : Site n) (r s : Index)
    (he : torusShift n c r = torusShift n c s) (hl : indexLength r + indexLength s < n) :
    r = s := by
  funext i
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_abs_lt_dvd (m := (n:ℤ))
  · rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]
    exact add_left_cancel (show c i + (r i:ZMod n) = c i + (s i:ZMod n) from congrFun he i)
  · have hi (d : Index) : |(d i:ℝ)| ≤ indexLength d :=
      Finset.single_le_sum (f := fun j => |(d j:ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have ht : |(r i:ℝ)-(s i:ℝ)| < n :=
      lt_of_le_of_lt ((abs_sub _ _).trans (add_le_add (hi r) (hi s))) hl
    exact_mod_cast ht

theorem rootLift_join (ha : 0 ≤ a) (c x : Site n) (r : Index)
    (h : a*indexLength r < ballHeight a (n/2) c x + ballHeight a (n/2) c (torusShift n x r)) :
    rootLift c x + r = rootLift c (torusShift n x r) := by
  apply short_unique c
  · rw [←torusShift_add,rootLift_end,rootLift_end]
  · have hh := indexLength_add_le (rootLift c x) r
    rw [rootLift_length] at hh
    rw [rootLift_length]
    linarith [ballHeight_short ha c x r h]

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.ballHeight
#print axioms XuGap.MagneticGrid.SignedCell.ballHeight_height
#print axioms XuGap.MagneticGrid.SignedCell.ballHeight_center
#print axioms XuGap.MagneticGrid.SignedCell.ballHeight_short
#print axioms XuGap.MagneticGrid.SignedCell.rootLift
#print axioms XuGap.MagneticGrid.SignedCell.rootLift_end
#print axioms XuGap.MagneticGrid.SignedCell.rootLift_length
#print axioms XuGap.MagneticGrid.SignedCell.short_unique
#print axioms XuGap.MagneticGrid.SignedCell.rootLift_join

/-!
# A spin change is invisible to every path strictly shorter than the return cost
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativeTorusWeight (Site)
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualNativeTorusLift (Torus)
open XuGap.ActualNativePhysicalSignDefect
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 170000
variable {m L : ℕ} {I J K : Type} {a b δ : ℝ}

open XuGap.ActualNativeTorusWeight
open XuGap.ActualNativePhysicalSignSize
open XuGap.ActualNativePhysicalSignMatrix
open XuGap.ActualNativeColorMatrix
open XuGap.ActualNativeQColor (COp QColor QColor_summable)
open XuGap.ActualNativeSpinColorLift
open XuGap.ActualMagneticSignedPaths (Step stepVector)
open XuGap.ActualMagneticPathTransport (displacement)
open XuGap.ActualNativeAxisOrder
open XuGap.ActualStationaryDeckCharacterPath948
open XuGap.ActualStationaryDeckCharacterDefect948
variable {n : ℕ} [NeZero n]
open XuGap.ActualStationaryDeckCharacter948
variable {χ χ' : Fin 4 → ℂ}

def rootFrame (χ χ' : Fin 4 → ℂ) (c x : Site n) :=
  phase χ c (rootLift c x) * star (phase χ' c (rootLift c x))

theorem rootFrame_norm (hχ : ∀ i, ‖χ i‖ = 1) (hχ' : ∀ i, ‖χ' i‖ = 1) (c x : Site n) :
    ‖rootFrame χ χ' c x‖ = 1 := by
  rw [rootFrame,norm_mul,norm_star,ActualStationaryDeckCharacter948.phase_norm χ hχ,ActualStationaryDeckCharacter948.phase_norm χ' hχ',one_mul]

theorem rootFrame_step (hχ : ∀ i, ‖χ i‖ = 1) (hχ' : ∀ i, ‖χ' i‖ = 1)
    (ha : 0 ≤ a) (c x : Site n) (r : Index)
    (h : a*indexLength r < ballHeight a (n/2) c x + ballHeight a (n/2) c (torusShift n x r)) :
    (rootFrame χ χ' c x * star (rootFrame χ χ' c (torusShift n x r))) * phase χ x r =
      phase χ' x r := by
  have hn : ∀ i, χ i ≠ 0 := fun i => norm_ne_zero_iff.mp (by rw [hχ]; norm_num)
  have hn' : ∀ i, χ' i ≠ 0 := fun i => norm_ne_zero_iff.mp (by rw [hχ']; norm_num)
  have e := rootLift_join ha c x r h
  have he (q : Fin 4 → ℂ) (hq : ∀ i, q i ≠ 0) :
      phase q c (rootLift c x) * phase q x r = phase q c (rootLift c (torusShift n x r)) := by
    rw [←e,phase_add q hq,rootLift_end]
  let y := torusShift n x r
  rw [rootFrame,rootFrame,StarMul.star_mul,star_star,←he χ' hn']
  calc
    _ = (phase χ c (rootLift c x) * phase χ x r * star (phase χ c (rootLift c y))) *
        (phase χ' c (rootLift c x) * star (phase χ' c (rootLift c x))) * phase χ' x r := by
          unfold y
          ring
    _ = _ := by
      rw [he χ hn,phase_unit (ActualStationaryDeckCharacter948.phase_norm χ hχ _ _),phase_unit (ActualStationaryDeckCharacter948.phase_norm χ' hχ' _ _),
        one_mul,one_mul]

theorem rootFrame_edges (hχ : ∀ i, ‖χ i‖ = 1) (hχ' : ∀ i, ‖χ' i‖ = 1)
    (ha : 0 ≤ a) (c : Site n) (U : Site n → Step → ColorMat) :
    Agrees a (ballHeight a (n/2) c) (face (rootFrame χ χ' c) (charU χ U)) (charU χ' U) := by
  intro x i h
  rw [face,charU,smul_smul,charU,rootFrame_step hχ hχ' ha c x _ (by rw [unit_length,mul_one]; exact h)]

variable [NeZero m] [NeZero L]

def onBase {R : Type} (f : Site (m*L) → R) (x : Site m) := f (place (anchor L) x ())

theorem Height.base {f : Site (m*L) → ℝ} (hf : Height (m*L) a f) (ha : 0 ≤ a) :
    Height m (a*L) (onBase f) := by
  refine ⟨fun _ => hf.nonneg _,fun x y => ?_⟩
  obtain ⟨r,hr,hl⟩ := torusNatDist_spec m x y
  have hh := hf.along ha (place (anchor L) x ()) (stretch L r)
  rw [anchor_end,hr,stretch_length,←mul_assoc,←indexNatLength_cast,hl] at hh
  exact hh

theorem rootFrame_base (hχ : ∀ i, ‖χ i‖ = 1) (hχ' : ∀ i, ‖χ' i‖ = 1)
    (ha : 0 ≤ a) (c : Site (m*L)) (U : Site m → Step → ColorMat) :
    Agrees (a*L) (onBase (ballHeight a (((m*L:ℕ):ℝ)/2) c))
      (face (onBase (rootFrame χ χ' c)) (charU χ U)) (charU χ' U) := by
  intro x i h
  have he := rootFrame_step hχ hχ' ha c (place (anchor L) x ()) (stretch L (stepVector i))
    (by rw [anchor_end,stretch_length,unit_length,mul_one]; exact h)
  rw [anchor_end,←anchor_jump () (),phase_place,phase_place] at he
  simp only [face,charU,onBase,smul_smul,he]

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.rootFrame
#print axioms XuGap.MagneticGrid.SignedCell.rootFrame_norm
#print axioms XuGap.MagneticGrid.SignedCell.rootFrame_step
#print axioms XuGap.MagneticGrid.SignedCell.rootFrame_edges
#print axioms XuGap.MagneticGrid.SignedCell.onBase
#print axioms XuGap.MagneticGrid.SignedCell.Height.base
#print axioms XuGap.MagneticGrid.SignedCell.rootFrame_base
