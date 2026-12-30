import SignedChangeGram

/-!
# A fresh center for each diagonal entry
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
variable [NeZero m] [NeZero L]
variable {f : Site (m*L) → ℝ} {u : Site (m*L) → ℂ}
variable {V V' : Links m L} {A A' : Config m} {k l : ℕ}
variable {S T : Matrix (Node m Unit) (Node m (Digit L)) ℂ}
variable {C C' : Matrix (Node m (Digit L)) (Node m (Digit L)) ℂ}
variable {R E G : ℝ}
variable {F : Sym Unit (Digit L)} {φ : Extension Unit (Digit L)}
variable {D B c : ℝ} {z : ℂ}

theorem PairData.spin_diagonal
    (h : PairData V A k l (z • smoothColumn V) C F φ b c D E R B δ)
    (h' : PairData V' A k l (z • smoothColumn V') C' F φ b c D E R B δ)
    (hz : ‖z-1‖ ≤ δ) (he : V.A = V'.A)
    (hg : 0 ≤ G)
    (dc : ∀ x : Site (m*L),
      let f := ballHeight (rate L b) (((m*L:ℕ):ℝ)/2) x
      let v := turnNode (digits L) (rootFrame V.χ V'.χ x)
      Both (legWeight (legNode (digits L) f) (legNode (digits L) f)) (turn v v C-C') G)
    (i : Node m (Ambient L)) :
    |(gramLog (occupiedGram V A k l z C) i i).re - (gramLog (occupiedGram V' A k l z C') i i).re| ≤
      logChange L b B G * Real.exp (-(rate L b*((m*L:ℕ):ℝ))) := by
  let x := place (positions L) i.1 i.2.1
  have ha := (h.small.rate h.narrow).1.le
  have hR : 0 ≤ ((m*L:ℕ):ℝ)/2 := by positivity
  have hf := ballHeight_height ha (((m*L:ℕ):ℝ)/2) x
  have hu := rootFrame_norm V.unit V'.unit x
  have hv := rootFrame_edges V.unit V'.unit ha x (nativeU V.A)
  have hc := rootFrame_base V.unit V'.unit ha x (nativeU A)
  have eq : nativeU V.A = nativeU V'.A := congrArg nativeU he
  have h1 := h.read_change h' hz hf hu (by rw [←eq]; exact hv) hc hg (dc x) i
  have hh : 2 * ballHeight (rate L b) (((m*L:ℕ):ℝ)/2) x (place (positions L) i.1 i.2.1) =
      rate L b * ((m*L:ℕ):ℝ) := by
    change 2 * ballHeight (rate L b) (((m*L:ℕ):ℝ)/2) x x = _
    rw [ballHeight_center ha hR]
    ring
  rw [hh] at h1
  exact h1

omit [NeZero L] in
theorem retained_difference {W W' : Matrix (Node m (Ambient L)) (Node m (Ambient L)) ℂ}
    (hw : chiral m L * W=W) (hw' : chiral m L * W'=W') {H : ℝ}
    (hd : ∀ i, |(gramLog (W*Wᴴ+1-chiral m L) i i).re -
      (gramLog (W'*W'ᴴ+1-chiral m L) i i).re| ≤ H) :
    |(∑ i, (gramLog (W*Wᴴ+1-chiral m L) i i).re) -
     (∑ i, (gramLog (W'*W'ᴴ+1-chiral m L) i i).re)| ≤ 6*((L:ℝ)^4+1)*(m:ℝ)^4*H := by
  rw [←Finset.sum_sub_distrib,←physical_count,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  by_cases h : retained L i.2.1 i.2.2.2 = true
  · rw [if_pos h,one_mul]
    exact hd i
  · rw [if_neg h,zero_mul]
    have hz := log_row_zero (fun j : Node m (Ambient L) => retained L j.2.1 j.2.2.2)
      hw i i (Bool.eq_false_iff.mpr h)
    have ht := log_row_zero (fun j : Node m (Ambient L) => retained L j.2.1 j.2.2.2)
      hw' i i (Bool.eq_false_iff.mpr h)
    change gramLog (W*Wᴴ+1-chiral m L) i i = 0 at hz
    change gramLog (W'*W'ᴴ+1-chiral m L) i i = 0 at ht
    rw [hz,ht,sub_self,abs_zero]

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.PairData.spin_diagonal
#print axioms XuGap.MagneticGrid.SignedCell.retained_difference

/-!
# The spin sensitivity of the positive occupied scalar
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
variable [NeZero m] [NeZero L]
variable {f : Site (m*L) → ℝ} {u : Site (m*L) → ℂ}
variable {V V' : Links m L} {A A' : Config m} {k l : ℕ}
variable {S T : Matrix (Node m Unit) (Node m (Digit L)) ℂ}
variable {C C' : Matrix (Node m (Digit L)) (Node m (Digit L)) ℂ}
variable {R E G : ℝ}
variable {F : Sym Unit (Digit L)} {φ : Extension Unit (Digit L)}
variable {D B c : ℝ} {z : ℂ}

def pressureChange (L m : ℕ) (b B G : ℝ) :=
  3*((L:ℝ)^4+1)*(m:ℝ)^4 * (logChange L b B G * Real.exp (-(rate L b*((m*L:ℕ):ℝ))))

omit [NeZero m] [NeZero L] in
theorem pressureChange_nonneg (L m : ℕ) (b B : ℝ) (hg : 0 ≤ G) :
    0 ≤ pressureChange L m b B G := by
  have hp := logChange_nonneg L b B hg
  unfold pressureChange
  positivity

theorem PairData.spin_pressure
    (h : PairData V A k l (z • smoothColumn V) C F φ b c D E R B δ)
    (h' : PairData V' A k l (z • smoothColumn V') C' F φ b c D E R B δ)
    (hz : ‖z-1‖ ≤ δ) (he : V.A = V'.A)
    (hg : 0 ≤ G)
    (dc : ∀ x : Site (m*L),
      let f := ballHeight (rate L b) (((m*L:ℕ):ℝ)/2) x
      let v := turnNode (digits L) (rootFrame V.χ V'.χ x)
      Both (legWeight (legNode (digits L) f) (legNode (digits L) f)) (turn v v C-C') G) :
    0 < occupiedRoot V A k l z C ∧ 0 < occupiedRoot V' A k l z C' ∧
      |Real.log (occupiedRoot V A k l z C) - Real.log (occupiedRoot V' A k l z C')| ≤
        pressureChange L m b B G := by
  have h1 := h.pressure
  have h2 := h'.pressure
  refine ⟨h1.1,h2.1,?_⟩
  have ht := retained_difference (occupiedMap_target V A k l z C) (occupiedMap_target V' A k l z C')
    (h.spin_diagonal h' hz he hg dc)
  have e1 : Real.log (occupiedRoot V A k l z C) =
      (∑ i, (gramLog (occupiedGram V A k l z C) i i).re)/2 := h1.2.2.1
  have e2 : Real.log (occupiedRoot V' A k l z C') =
      (∑ i, (gramLog (occupiedGram V' A k l z C') i i).re)/2 := h2.2.2.1
  rw [e1,e2,←sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  exact ht.trans_eq (by unfold pressureChange; ring)

theorem PairData.spin_empty
    (h : PairData V A k l (z • smoothColumn V) 0 F φ b c D E R B δ)
    (h' : PairData V' A k l (z • smoothColumn V') 0 F φ b c D E R B δ)
    (hz : ‖z-1‖ ≤ δ) (he : V.A = V'.A) :
    0 < occupiedRoot V A k l z 0 ∧ 0 < occupiedRoot V' A k l z 0 ∧
      |Real.log (occupiedRoot V A k l z 0) - Real.log (occupiedRoot V' A k l z 0)| ≤
        pressureChange L m b B 0 := by
  apply h.spin_pressure h' hz he le_rfl
  intro x f v
  rw [turn_zero,sub_zero]
  exact unaltered _ _ _

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.pressureChange
#print axioms XuGap.MagneticGrid.SignedCell.pressureChange_nonneg
#print axioms XuGap.MagneticGrid.SignedCell.PairData.spin_pressure
#print axioms XuGap.MagneticGrid.SignedCell.PairData.spin_empty

/-!
# A common rate and one positive threshold, with no graph hypothesis at the first step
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

theorem smooth_spin_change :
    ∃ b ε : ℝ, 0 < b ∧ 0 < ε ∧
      ∀ (l k m : ℕ) [NeZero m] (V V' : Links m (oddSide l)) (A : Config m)
        (z : ℂ) (δ : ℝ), 0 ≤ δ → δ*(oddSide l:ℝ)^56 ≤ ε → ‖z-1‖ ≤ δ →
        V.A = V'.A → loops V.A δ → loops A δ → Compatible V A δ →
        let x := occupiedRoot V A k (joinHalf l k) z 0
        let y := occupiedRoot V' A k (joinHalf l k) z 0
        0 < x ∧ 0 < y ∧ |Real.log x - Real.log y| ≤ pressureChange (oddSide l) m b inverseConstant 0 := by
  obtain ⟨b,ε,hb,hε,h⟩ := smooth_threshold
  refine ⟨b,ε,hb,hε,?_⟩
  intro l k m _ V V' A z δ hd hs hz he hv hc ht
  have hg := (both_zero (m:=m) (a:=rate (oddSide l) b) (digits (oddSide l))
    (digits (oddSide l))).mono hd
  have h1 := h l k m V A 0 z δ hd hs hz hv hc ht hg
  have ht' : Compatible V' A δ := by
    unfold Compatible at ht ⊢
    rw [←he]
    exact ht
  have h2 := h l k m V' A 0 z δ hd hs hz (he ▸ hv) hc ht' hg
  exact h1.spin_empty h2 hz he

theorem smooth_signed_change :
    ∃ b ε : ℝ, 0 < b ∧ 0 < ε ∧
      ∀ (l k m : ℕ) [NeZero m] (V : Config (m*oddSide l)) (ap aq : Fin 4 → Bool)
        (A : Config m) (z : ℂ) (δ : ℝ), 0 ≤ δ → δ*(oddSide l:ℝ)^56 ≤ ε → ‖z-1‖ ≤ δ →
        loops V δ → loops A δ → Compatible (signed V ap) A δ →
        let x := occupiedRoot (signed V ap) A k (joinHalf l k) z 0
        let y := occupiedRoot (signed V aq) A k (joinHalf l k) z 0
        0 < x ∧ 0 < y ∧ |Real.log x - Real.log y| ≤ pressureChange (oddSide l) m b inverseConstant 0 := by
  obtain ⟨b,ε,hb,hε,h⟩ := smooth_spin_change
  refine ⟨b,ε,hb,hε,?_⟩
  intro l k m _ V ap aq A z δ hd hs hz hv hc ht
  exact h l k m (signed V ap) (signed V aq) A z δ hd hs hz rfl hv hc ht

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.smooth_spin_change
#print axioms XuGap.MagneticGrid.SignedCell.smooth_signed_change

/-!
# Remote changes of actual gauge fields, without restricting the spin-preserving radius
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
variable [NeZero m] [NeZero L]
variable {f : Site (m*L) → ℝ} {u : Site (m*L) → ℂ}
variable {V V' : Links m L} {A A' : Config m} {k l : ℕ}
variable {S T : Matrix (Node m Unit) (Node m (Digit L)) ℂ}
variable {C C' : Matrix (Node m (Digit L)) (Node m (Digit L)) ℂ}
variable {R E G : ℝ}
variable {F : Sym Unit (Digit L)} {φ : Extension Unit (Digit L)}
variable {D B c : ℝ} {z : ℂ}

theorem Height.agree_from_sites {n : ℕ} [NeZero n] {g : Site n → ℝ}
    {U U' : Site n → Step → ColorMat} (hf : Height n a g) (ha : 0 ≤ a)
    (hh : ∀ x, 0 < g x → ∀ s, U x s = U' x s) : Agrees a g U U' := by
  intro x s h
  exact hh x (by linarith [(hf.step ha x s).2]) s

theorem ballHeight_inside {n : ℕ} [NeZero n] {c x : Site n} (ha : 0 ≤ a)
    (hh : 0 < ballHeight a R c x) : (torusNatDist n c x:ℝ) < R := by
  apply lt_of_not_ge
  intro hn
  have he : ballHeight a R c x = 0 := max_eq_left (mul_nonpos_of_nonneg_of_nonpos ha
    (sub_nonpos.mpr hn))
  rw [he] at hh
  exact (lt_irrefl _ hh)

omit [NeZero m] [NeZero L] in
theorem face_trivial {n : ℕ} (U : Site n → Step → ColorMat) :
    face (fun _ => 1) U = U := by
  funext x i
  simp [face]

theorem PairData.remote
    (h : PairData V A k l (z • smoothColumn V) 0 F φ b c D E R B δ)
    (h' : PairData V' A' k l (z • smoothColumn V') 0 F φ b c D E R B δ)
    (hz : ‖z-1‖ ≤ δ) (he : V.χ = V'.χ)
    (i : Node m (Ambient L)) {r : ℝ} (hr : 0 ≤ r)
    (hv : ∀ x, (torusNatDist (m*L) (place (positions L) i.1 i.2.1) x:ℝ) < r →
      ∀ s, nativeU V.A x s = nativeU V'.A x s)
    (hc : ∀ x, (torusNatDist (m*L) (place (positions L) i.1 i.2.1) (place (anchor L) x ()):ℝ) < r →
      ∀ s, nativeU A x s = nativeU A' x s) :
    |(gramLog (occupiedGram V A k l z 0) i i).re - (gramLog (occupiedGram V' A' k l z 0) i i).re| ≤
      logChange L b B 0 * Real.exp (-(2*(rate L b*r))) := by
  let x := place (positions L) i.1 i.2.1
  have ha := (h.small.rate h.narrow).1.le
  have hf := ballHeight_height ha r x
  have h1 := hf.agree_from_sites (U:=nativeU V.A) (U':=nativeU V'.A) ha
    (fun y hy => hv y (ballHeight_inside ha hy))
  have h2 := (hf.base ha).agree_from_sites (U:=nativeU A) (U':=nativeU A') (by positivity)
    (fun y hy => hc y (ballHeight_inside ha hy))
  have h3 : ballHeight (rate L b) r x (place (positions L) i.1 i.2.1) = rate L b * r :=
    ballHeight_center ha hr x
  rw [←h3]
  apply h.read_change h' hz hf (u:=fun _ => 1) (fun _ => norm_one) _ _ le_rfl _ i
  · rw [face_trivial,he]
    exact h1.signed _
  · change Agrees _ _ (face (fun _ => 1) _) _
    rw [face_trivial,he]
    exact h2.signed _
  · rw [turn_zero,sub_zero]
    exact unaltered _ _ _

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.Height.agree_from_sites
#print axioms XuGap.MagneticGrid.SignedCell.ballHeight_inside
#print axioms XuGap.MagneticGrid.SignedCell.face_trivial
#print axioms XuGap.MagneticGrid.SignedCell.PairData.remote
