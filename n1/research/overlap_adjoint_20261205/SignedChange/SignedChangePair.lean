import SignedChangeDeck

/-!
# Endpoint costs on the two summands of the ambient space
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

def legNode (p : Off L I) (f : Site (m*L) → ℝ) (x : Node m I) :=
  Real.exp (f (place p x.1 x.2.1))

def turnNode (p : Off L I) (u : Site (m*L) → ℂ) (x : Node m I) :=
  u (place p x.1 x.2.1)

omit [NeZero m] [NeZero L] in
theorem turnNode_unit (hu : ∀ x, ‖u x‖ = 1) (p : Off L I) (i : Node m I) :
    ‖turnNode p u i‖ = 1 := hu _

theorem Height.node (hf : Height (m*L) a f) (p : Off L I) (q : Off L J) :
    Legs (weight m a p q) (legNode p f) (legNode q f) := by
  refine ⟨fun _ _ => (Real.exp_pos _).le,fun _ => (Real.exp_pos _).le,
    fun _ => (Real.exp_pos _).le,fun i j => ?_,fun i j => ?_⟩
  · rw [legNode,weight,legNode,←Real.exp_add,Real.exp_le_exp]
    exact hf.move _ _
  · rw [legNode,legNode,weight,←Real.exp_add,Real.exp_le_exp,add_comm,dist,torusNatDist_symm]
    exact hf.move _ _

theorem Height.atNode (hf : Height (m*L) a f) (p : Off L I) (x : Node m I) :
    1 ≤ legNode p f x := Real.one_le_exp (hf.nonneg _)

variable {X : Matrix (Node m I) (Node m I) ℂ} {Y : Matrix (Node m I) (Node m J) ℂ}
variable {Z : Matrix (Node m J) (Node m I) ℂ} {T : Matrix (Node m J) (Node m J) ℂ}

omit [NeZero m] [NeZero L] in
theorem turn_quad (p : Off L I) (q : Off L J) (u : Site (m*L) → ℂ)
    (X : Matrix (Node m I) (Node m I) ℂ) (Y : Matrix (Node m I) (Node m J) ℂ)
    (Z : Matrix (Node m J) (Node m I) ℂ) (T : Matrix (Node m J) (Node m J) ℂ) :
    turn (turnNode (offset p q) u) (turnNode (offset p q) u) (quad X Y Z T) =
      quad (turn (turnNode p u) (turnNode p u) X) (turn (turnNode p u) (turnNode q u) Y)
        (turn (turnNode q u) (turnNode p u) Z) (turn (turnNode q u) (turnNode q u) T) := by
  ext ⟨x,i|i,v⟩ ⟨y,j|j,w⟩ <;> rfl

variable {p : Off L I} {q : Off L J} {r s t d M : ℝ}
variable [Fintype I] [Fintype J]

omit [NeZero L] in
theorem Both.block_change
    (hX : Both (legWeight (legNode p f) (legNode p f)) X r)
    (hY : Both (legWeight (legNode p f) (legNode q f)) Y s)
    (hZ : Both (legWeight (legNode q f) (legNode p f)) Z t)
    (hT : Both (legWeight (legNode q f) (legNode q f)) T d)
    (h₀ : r+s ≤ M) (h₁ : t+d ≤ M) (h₂ : r+t ≤ M) (h₃ : s+d ≤ M) :
    Both (legWeight (legNode (offset p q) f) (legNode (offset p q) f)) (SignedCell.quad X Y Z T) M := by
  have hs (g : Node m (I ⊕ J) → ℝ) :
      (∑ x, g x) = (∑ x : Node m I, g (x.1,Sum.inl x.2.1,x.2.2)) +
                     ∑ x : Node m J, g (x.1,Sum.inr x.2.1,x.2.2) := by
    rw [←(splitNode m I J).symm.sum_comp g,Fintype.sum_sum_type]
    rfl
  constructor
  · rintro ⟨x,i|i,v⟩ <;> rw [hs]
    · exact (add_le_add (hX.1 (x,i,v)) (hY.1 (x,i,v))).trans h₀
    · exact (add_le_add (hZ.1 (x,i,v)) (hT.1 (x,i,v))).trans h₁
  · rintro ⟨x,i|i,v⟩ <;> rw [hs]
    · exact (add_le_add (hX.2 (x,i,v)) (hZ.2 (x,i,v))).trans h₂
    · exact (add_le_add (hY.2 (x,i,v)) (hT.2 (x,i,v))).trans h₃

omit [NeZero L] in
theorem unaltered (p : Off L I) (q : Off L J) (f : Site (m*L) → ℝ) :
    Both (legWeight (legNode p f) (legNode q f)) (0 : Matrix (Node m I) (Node m J) ℂ) 0 := by
  simp [Both]

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.legNode
#print axioms XuGap.MagneticGrid.SignedCell.turnNode
#print axioms XuGap.MagneticGrid.SignedCell.turnNode_unit
#print axioms XuGap.MagneticGrid.SignedCell.Height.node
#print axioms XuGap.MagneticGrid.SignedCell.Height.atNode
#print axioms XuGap.MagneticGrid.SignedCell.turn_quad
#print axioms XuGap.MagneticGrid.SignedCell.Both.block_change
#print axioms XuGap.MagneticGrid.SignedCell.unaltered

/-!
# Simultaneous comparison of the fine projection and the complementary coarse projection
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

theorem pair_change (k l : ℕ)
    (hf : Height (m*L) a f) (ha : 0 ≤ a) (hl : a*L ≤ nativeRate)
    (hu : ∀ x, ‖u x‖ = 1)
    (hv : Agrees a f (face u (charU V.χ (nativeU V.A))) (charU V'.χ (nativeU V'.A)))
    (hc : Agrees (a*L) (onBase f) (face (onBase u) (charU V.χ (nativeU A)))
      (charU V'.χ (nativeU A')))
    (hd : 0 ≤ δ) (hA : loops V.A δ) (hB : loops V'.A δ)
    (hC : loops A δ) (hD : loops A' δ) (hs : loss δ ≤ 1/2) :
    Both (legWeight (legNode (positions L) f) (legNode (positions L) f))
      (turn (turnNode (positions L) u) (turnNode (positions L) u) (pairProjection V A k l)
        - pairProjection V' A' k l) projectionChange := by
  have ha' : a ≤ nativeRate := (le_mul_of_one_le_right ha width).trans hl
  have h1 := signed_occupied_change V.unit V'.unit k hf ha ha' hu hv hd hA hB hs
  have h2 := signed_occupied_change V.unit V'.unit l (hf.base ha) (by positivity) hl
    (fun _ => hu _) hc hd hC hD hs
  have h3 : Both (legWeight (legSite (onBase f)) (legSite (onBase f)))
      (turn (turnSite (onBase u)) (turnSite (onBase u)) (1-occupied V.χ V.unit l A)
        - (1-occupied V'.χ V'.unit l A')) projectionChange := by
    rw [turn_sub,turn_one (show ∀ i, ‖turnSite (onBase u) i‖ = 1 from fun _ => hu _),
      sub_sub_sub_cancel_left,←neg_sub]
    exact h2.neg
  have h4 : Both (legWeight (legNode (digits L) f) (legNode (digits L) f))
      (turn (turnNode (digits L) u) (turnNode (digits L) u) (fineOccupied V k)
        - fineOccupied V' k) projectionChange := h1.relabel (regrid m L)
  have h5 : Both (legWeight (legNode (anchor L) f) (legNode (anchor L) f))
      (turn (turnNode (anchor L) u) (turnNode (anchor L) u) (coarseEmpty V A l)
        - coarseEmpty V' A' l) projectionChange := h3.relabel (unroot m)
  rw [pairProjection,pairProjection,positions,turn_quad,turn_zero,turn_zero,quad_sub,sub_zero,sub_zero]
  exact h4.block_change (unaltered _ _ _) (unaltered _ _ _) h5
    (by simp) (by simp) (by simp) (by simp)

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.pair_change

/-!
# Agreement on the entire support of a smooth row entry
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

theorem travel_agreement
    (hf : Height (m*L) a f) (ha : 0 ≤ a) (hu : ∀ x, ‖u x‖ = 1)
    (hv : Agrees a f (face u (charU V.χ (nativeU V.A))) (charU V'.χ (nativeU V'.A)))
    (p : Off L I) (q : Off L J) (x : Site m) (i : I) (j : J) (r : Index)
    (h : a*reach L r < f (place p x i) + f (place q (torusShift m x r) j)) :
    (u (place p x i) * star (u (place q (torusShift m x r) j))) • travel V p q x i j r =
      travel V' p q x i j r := by
  have he : physicalOrderTransport (m*L) (face u (charU V.χ (nativeU V.A)))
      (place p x i) (jump p q i j r) =
      physicalOrderTransport (m*L) (charU V'.χ (nativeU V'.A)) (place p x i) (jump p q i j r) := by
    by_contra hn
    have hs := hv.travel hf ha _ _ hn
    rw [jump_end] at hs
    exact (not_le.mpr h) (hs.trans (mul_le_mul_of_nonneg_left (jump_length p q i j r) ha))
  rw [face_travel _ hu,jump_end] at he
  exact he

theorem smooth_agreement
    (hf : Height (m*L) a f) (ha : 0 ≤ a) (hl : a*L ≤ nativeRate)
    (hu : ∀ x, ‖u x‖ = 1)
    (hv : Agrees a f (face u (charU V.χ (nativeU V.A))) (charU V'.χ (nativeU V'.A)))
    (x : Node m Unit) (y : Node m (Digit L))
    (h : Real.exp (12*nativeRate) < legWeight (legNode (anchor L) f) (legNode (digits L) f) x y) :
    turn (turnNode (anchor L) u) (turnNode (digits L) u) (smoothColumn V) x y =
      smoothColumn V' x y := by
  rw [turn,Matrix.of_apply,smooth_sum,smooth_sum,Matrix.sum_apply,Matrix.sum_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  rcases x with ⟨x,i,s⟩
  rcases y with ⟨y,j,t⟩
  by_cases e : y = torusShift m x r
  · subst y
    rw [legWeight,legNode,legNode,←Real.exp_add] at h
    have he := travel_agreement hf ha hu hv (anchor L) (digits L) x i j r
      (Real.exp_lt_exp.mp ((support_rate hl hr).trans_lt h))
    simp only [smoothTerm,block,if_true,turnNode,←he,colorEntry,ContinuousLinearMap.smul_apply,
      inner_smul_right]
    ring
  · simp [smoothTerm,block,e]

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.travel_agreement
#print axioms XuGap.MagneticGrid.SignedCell.smooth_agreement

/-!
# A marked wave row costs only its support radius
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

theorem Both.support_bound [Fintype I] [Fintype J] {v w : I → J → ℝ}
    {C D : ℝ} {X : Matrix I J ℂ} (h : Both w X C)
    (hw : ∀ i j, 1 ≤ w i j) (hd : 0 ≤ D) (hs : ∀ i j, D < v i j → X i j = 0) :
    Both v X (D*C) := by
  have he (i : I) (j : J) : v i j * ‖X i j‖ ≤ D * (w i j * ‖X i j‖) := by
    rcases le_or_gt (v i j) D with hl|hl
    · rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (hl.trans (le_mul_of_one_le_right hd (hw i j))) (norm_nonneg _)
    · rw [hs i j hl,norm_zero,mul_zero,mul_zero,mul_zero]
  constructor
  · intro i
    refine (Finset.sum_le_sum fun j _ => he i j).trans ?_
    rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h.1 i) hd
  · intro j
    refine (Finset.sum_le_sum fun i _ => he i j).trans ?_
    rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h.2 j) hd

def waveChange (L : ℕ) := 4 * Real.exp (12*nativeRate)*endCost*(L:ℝ)^2

omit [NeZero L] in
theorem waveChange_nonneg (L : ℕ) : 0 ≤ waveChange L := by
  have h := end_pos
  unfold waveChange
  positivity

theorem wave_change
    (hf : Height (m*L) a f) (ha : 0 ≤ a) (hl : a*L ≤ nativeRate)
    (hu : ∀ x, ‖u x‖ = 1)
    (hv : Agrees a f (face u (charU V.χ (nativeU V.A))) (charU V'.χ (nativeU V'.A)))
    {z : ℂ} (hz : ‖z‖ ≤ 2) :
    Both (legWeight (legNode (anchor L) f) (legNode (digits L) f))
      (turn (turnNode (anchor L) u) (turnNode (digits L) u) (z • smoothColumn V) -
        z • smoothColumn V') (waveChange L) := by
  have h1 := (smooth_bound V ha hl).turn (turnNode_unit hu (anchor L)) (turnNode_unit hu (digits L))
  have h2 := (smooth_bound V' ha hl).neg
  have hw := weight_ge (m:=m) ha (anchor L) (digits L)
  have h3 := h1.add h2 (fun i j => zero_le_one.trans (hw i j))
  have h4 := h3.support_bound (v:=legWeight (legNode (anchor L) f) (legNode (digits L) f))
    hw (Real.exp_pos (12*nativeRate)).le (by
      intro i j he
      rw [Matrix.add_apply,Matrix.neg_apply,smooth_agreement hf ha hl hu hv i j he,add_neg_cancel])
  rw [turn_smul,sub_eq_add_neg,←smul_neg,←smul_add]
  apply (h4.smul z).mono
  have hp := end_pos
  exact (mul_le_mul_of_nonneg_right hz (by positivity)).trans_eq (by unfold waveChange; ring)

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.Both.support_bound
#print axioms XuGap.MagneticGrid.SignedCell.waveChange
#print axioms XuGap.MagneticGrid.SignedCell.waveChange_nonneg
#print axioms XuGap.MagneticGrid.SignedCell.wave_change

/-!
# Uniform ordinary cost of the two signed projections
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

open XuGap.ActualNativeSpectralProjection
variable {f : Site n → ℝ} {A A' : Config n} {k : ℕ} {χ χ' : Fin 4 → ℂ}

def projectionSize := (1 + (12*nativeMoment 0)*2)/2

theorem projectionSize_nonneg : 0 ≤ projectionSize := by
  have h := nativeMoment_nonneg 0
  unfold projectionSize
  positivity

theorem occupied_size (hχ : ∀ i, ‖χ i‖ = 1) (k : ℕ)
    (hd : 0 ≤ δ) (hA : loops A δ) (hs : loss δ ≤ 1/2) :
    Both (fullWeight n) (occupied χ hχ k A) projectionSize ∧
    Both (fullWeight n) (1-occupied χ hχ k A) projectionSize := by
  have hw := full_step n
  have hn := nativeMoment_nonneg 0
  have hE : Both (fullWeight n) (charSignSource χ k A * charSignSource χ k A - 1) (1/2) :=
    Both.mono (char_weighted_defect χ hχ k A δ hd hA) hs
  have hx := char_hermitian χ hχ k A
  have h1 := (char_full_bound hχ k A).mul (half_summation hw hE).2 (by positivity)
    (by norm_num) hw.pos hw.pos hw.pos hw.tri
  rw [←half_formula hw hx hE] at h1
  have hi := identity_both hw.diag
  have he : occupied χ hχ k A = (1/2:ℂ) • (1 + -spectralSign _ hx) := by
    unfold occupied positiveProjection
    module
  constructor
  · rw [he]
    apply ((hi.add h1.neg hw.pos).smul _).mono
    norm_num [projectionSize]
    exact le_of_eq (by ring)
  · rw [occupied,sub_sub_cancel,positiveProjection]
    apply ((hi.add h1 hw.pos).smul _).mono
    norm_num [projectionSize]
    exact le_of_eq (by ring)

variable [NeZero m] [NeZero L]

theorem pair_size (V : Links m L) (B : Config m) (k l : ℕ)
    (ha : 0 ≤ a) (hl : a*L ≤ nativeRate)
    (hd : 0 ≤ δ) (hA : loops V.A δ) (hB : loops B δ) (hs : loss δ ≤ 1/2) :
    Both (weight m a (positions L) (positions L)) (pairProjection V B k l) projectionSize := by
  have ha' : a ≤ nativeRate := (le_mul_of_one_le_right ha width).trans hl
  have h1 := (occupied_size V.unit k hd hA hs).1.relabel (regrid m L)
  have h2 := (occupied_size V.unit l hd hB hs).2.relabel (unroot m)
  have he : Both (weight m a (digits L) (digits L)) (fineOccupied V k) projectionSize := by
    apply h1.weaken
    intro i j
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha' (dist_nonneg _ _ _ _))
  have hc : Both (weight m a (anchor L) (anchor L)) (coarseEmpty V B l) projectionSize := by
    apply h2.weaken
    intro i j
    refine Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left (anchor_distance i j) ha).trans ?_)
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)
  exact he.diagonal hc le_rfl le_rfl

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.projectionSize
#print axioms XuGap.MagneticGrid.SignedCell.projectionSize_nonneg
#print axioms XuGap.MagneticGrid.SignedCell.occupied_size
#print axioms XuGap.MagneticGrid.SignedCell.pair_size
