import SignedChangePair
import SignedChangeFrame

/-!
# Ordinary and changed costs of the chiral row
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

theorem turn_mask [DecidableEq I] {v : I → ℂ} (hv : ∀ i, ‖v i‖ = 1) (g : I → Bool) :
    turn v v (diagKeep g) = diagKeep g := by
  ext i j
  by_cases h : i=j
  · subst j
    exact turn_diag hv _ _
  · simp [turn,diagKeep,diagonal_apply_ne _ h]

theorem node_unit [Fintype I] [DecidableEq I] (p : Off L I) :
    Both (weight m a p p) 1 1 :=
  identity_both (fun i => by rw [weight,dist_diag,mul_zero,Real.exp_zero])

theorem graph_unit (h : Both (weight m a (digits L) (digits L)) C 1) :
    Both (weight m a (digits L) (digits L)) (1+C) 2 :=
  ((node_unit _).add h (fun _ _ => (Real.exp_pos _).le)).mono (by norm_num)

theorem row_size (ha : 0 ≤ a) (hr : 0 ≤ R)
    (hs : Both (weight m a (anchor L) (digits L)) S R)
    (hc : Both (weight m a (digits L) (digits L)) C 1) :
    Both (weight m a (positions L) (positions L)) (transfer S C) (2+2*R) := by
  apply keep_bound _ (fun _ _ => (Real.exp_pos _).le)
  exact (graph_unit hc).quad hs.star (hs.compose (graph_unit hc) ha hr (by norm_num))
    (node_unit _) (by linarith) (by linarith) (by linarith) (by linarith)

theorem row_change (hf : Height (m*L) a f) (hu : ∀ x, ‖u x‖ = 1)
    (hr : 0 ≤ R) (he : 0 ≤ E) (hg : 0 ≤ G)
    (hs : Both (weight m a (anchor L) (digits L)) S R)
    (hc : Both (weight m a (digits L) (digits L)) C' 1)
    (ds : Both (legWeight (legNode (anchor L) f) (legNode (digits L) f))
      (turn (turnNode (anchor L) u) (turnNode (digits L) u) S - T) E)
    (dc : Both (legWeight (legNode (digits L) f) (legNode (digits L) f))
      (turn (turnNode (digits L) u) (turnNode (digits L) u) C - C') G) :
    Both (legWeight (legNode (positions L) f) (legNode (positions L) f))
      (turn (turnNode (positions L) u) (turnNode (positions L) u) (transfer S C)
        - transfer T C') (G+R*G+2*E) := by
  have hv := turnNode_unit hu (positions L)
  have hj := turnNode_unit hu (digits L)
  have hk := turnNode_unit hu (anchor L)
  have hm : turn (turnNode (positions L) u) (turnNode (positions L) u) (chiral m L) =
      chiral m L := turn_mask hv _
  have dg : Both (legWeight (legNode (digits L) f) (legNode (digits L) f))
      (turn (turnNode (digits L) u) (turnNode (digits L) u) (1+C) - (1+C')) G := by
    rw [turn_add,turn_one hj,add_sub_add_left_eq_sub]
    exact dc
  have dl := (hs.turn hk hj).change_mul (graph_unit hc) ds dg
    (hf.node _ _) (hf.node _ _) hr (by norm_num) he hg
  rw [transfer,transfer,turn_mul _ _ hv,hm,←Matrix.mul_sub,positions,turn_quad,
    turn_adj,turn_mul _ _ hj,turn_one hk,quad_sub,sub_self]
  apply keep_bound _ (legWeight_nonneg (hf.node (positions L) (positions L)).left
    (hf.node (positions L) (positions L)).right)
  have hp := mul_nonneg hr hg
  exact dg.block_change ds.change_star dl (unaltered _ _ _)
    (by linarith) (by linarith) (by linarith) (by linarith)

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.turn_mask
#print axioms XuGap.MagneticGrid.SignedCell.node_unit
#print axioms XuGap.MagneticGrid.SignedCell.graph_unit
#print axioms XuGap.MagneticGrid.SignedCell.row_size
#print axioms XuGap.MagneticGrid.SignedCell.row_change

/-!
# Carrying both endpoint weights to the two completed Grams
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

variable {p : Off L I} [Fintype I] [DecidableEq I]
variable {W W' P P' : Matrix (Node m I) (Node m I) ℂ} {D E G : ℝ}

theorem both_gram_change (hf : Height (m*L) a f) (hu : ∀ x, ‖u x‖ = 1)
    (hd : 0 ≤ D) (he : 0 ≤ E)
    (hs : Both (weight m a p p) W D) (ht : Both (weight m a p p) W' D)
    (dw : Both (legWeight (legNode p f) (legNode p f))
      (turn (turnNode p u) (turnNode p u) W-W') E)
    (dp : Both (legWeight (legNode p f) (legNode p f))
      (turn (turnNode p u) (turnNode p u) P-P') G) :
    Both (legWeight (legNode p f) (legNode p f))
      (turn (turnNode p u) (turnNode p u) (W*Wᴴ+1-P)-(W'*W'ᴴ+1-P')) (2*D*E+G) ∧
    Both (legWeight (legNode p f) (legNode p f))
      (turn (turnNode p u) (turnNode p u) (Wᴴ*W+1-P)-(W'ᴴ*W'+1-P')) (2*D*E+G) := by
  have hv := turnNode_unit hu p
  have hl := hf.node p p
  have hp := legWeight_nonneg hl.left hl.right
  have h1 := hs.turn hv hv
  have h2 := (h1.change_mul ht.star dw dw.change_star hl hl hd hd he he).change_diag.diff dp hp
  have h3 := (h1.star.change_mul ht dw.change_star dw hl hl hd hd he he).change_diag.diff dp hp
  rw [turn_sub,turn_sub,turn_add,turn_add,turn_one hv,turn_mul _ _ hv,turn_mul _ _ hv,turn_adj]
  constructor
  · rw [sub_sub_sub_comm]
    exact h2.mono (by exact le_of_eq (by ring))
  · rw [sub_sub_sub_comm]
    exact h3.mono (by exact le_of_eq (by ring))

variable {Y Y' : Matrix (Node m I) (Node m I) ℂ}

theorem completed_change (hf : Height (m*L) a f) (ha : 0 ≤ a) (hu : ∀ x, ‖u x‖ = 1)
    (hd : 0 ≤ D) (he : 0 ≤ E)
    (hs : Both (weight m a p p) W D) (ht : Both (weight m a p p) W' D)
    (hp : Both (weight m a p p) P projectionSize) (hq : Both (weight m a p p) P' projectionSize)
    (dw : Both (legWeight (legNode p f) (legNode p f))
      (turn (turnNode p u) (turnNode p u) W-W') E)
    (dp : Both (legWeight (legNode p f) (legNode p f))
      (turn (turnNode p u) (turnNode p u) P-P') projectionChange)
    (g : Node m I → Bool) :
    let X := W*P
    let X' := W'*P'
    let H := 2*(D*projectionSize)*(D*projectionChange+E*projectionSize)
    Both (legWeight (legNode p f) (legNode p f))
      (turn (turnNode p u) (turnNode p u) (X*Xᴴ+1-diagKeep g)-(X'*X'ᴴ+1-diagKeep g)) H ∧
    Both (legWeight (legNode p f) (legNode p f))
      (turn (turnNode p u) (turnNode p u) (Xᴴ*X+1-P)-(X'ᴴ*X'+1-P')) (H+projectionChange) := by
  have hv := turnNode_unit hu p
  have hl := hf.node p p
  have hn := projectionSize_nonneg
  have hc := projectionChange_nonneg
  have h1 := hs.compose hp ha hd hn
  have h2 := ht.compose hq ha hd hn
  have h3 := (hs.turn hv hv).change_mul hq dw dp hl hl hd hn he hc
  rw [←turn_mul _ _ hv] at h3
  have h4 : Both (legWeight (legNode p f) (legNode p f))
      (turn (turnNode p u) (turnNode p u) (diagKeep g)-diagKeep g) 0 := by
    rw [turn_mask hv]
    exact Both.zero_change _ _
  exact ⟨(both_gram_change hf hu (by positivity) (by positivity) h1 h2 h3 h4).1.mono
    (add_zero _).le,(both_gram_change hf hu (by positivity) (by positivity) h1 h2 h3 dp).2⟩

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.both_gram_change
#print axioms XuGap.MagneticGrid.SignedCell.completed_change

/-!
# Exact ray comparison after conjugation by the spin frame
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

variable {p : Off L I} [Fintype I] [DecidableEq I]
variable {X Y : Matrix (Node m I) (Node m I) ℂ}
variable {F : Sym I I} {φ ψ : Extension I I} {c t T D E B H : ℝ}

theorem GramComparison.change (hx : GramComparison V p X F φ b c t T D E B δ)
    (hy : GramComparison V' p Y F ψ b c t T D E B δ)
    (hf : Height (m*L) (rate L b) f) (hu : ∀ x, ‖u x‖ = 1)
    (hh : 0 ≤ H)
    (d : Both (legWeight (legNode p f) (legNode p f)) (turn (turnNode p u) (turnNode p u) X-Y) H) :
    Both (legWeight (legNode p f) (legNode p f))
      (gramLog (turn (turnNode p u) (turnNode p u) X)-gramLog Y)
      ((2*(inversePrice b T B*(L:ℝ)^14))*H*(2*(inversePrice b T B*(L:ℝ)^14))) := by
  have hv := turnNode_unit hu p
  have hs := hx.scales
  have hB : 0 ≤ inversePrice b T B :=
    mul_nonneg (coverCost_nonneg hs.total b) (mul_nonneg (by norm_num) hs.inverse)
  apply gramLog_change_bound (turn_positive _ hx.actual) hy.actual (turn_inverse hv hx.unit).1
    hy.unit (hf.node _ _) hh (by positivity) (by positivity) d _ (fun _ h => (hy.ray h).inverse)
  intro r hr
  rw [turn_segment hv,(turn_inverse hv (hx.ray hr).unit).2]
  exact (hx.ray hr).inverse.turn hv hv

theorem GramComparison.diagonal_change (hx : GramComparison V p X F φ b c t T D E B δ)
    (hy : GramComparison V' p Y F ψ b c t T D E B δ)
    (hf : Height (m*L) (rate L b) f) (hu : ∀ x, ‖u x‖ = 1)
    (hh : 0 ≤ H)
    (d : Both (legWeight (legNode p f) (legNode p f)) (turn (turnNode p u) (turnNode p u) X-Y) H)
    (i : Node m I) :
    |(gramLog X i i).re - (gramLog Y i i).re| ≤
      ((2*(inversePrice b T B*(L:ℝ)^14))*H*(2*(inversePrice b T B*(L:ℝ)^14))) *
        Real.exp (-(2*f (place p i.1 i.2.1))) := by
  have h := gramLog_diagonal_bound (hx.change hy hf hu hh d) (fun j => Real.exp_pos _) i
  rw [turn_read (turnNode_unit hu _) hx.actual hx.unit,legNode,←Real.exp_add,←two_mul,div_eq_mul_inv,
    ←Real.exp_neg] at h
  exact h

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.GramComparison.change
#print axioms XuGap.MagneticGrid.SignedCell.GramComparison.diagonal_change

/-!
# Constants for the actual smooth column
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

def waveSize (L : ℕ) := 2*endCost*(L:ℝ)^2

def gramChange (L : ℕ) (G : ℝ) :=
  2*((2+2*waveSize L)*projectionSize)*
    ((2+2*waveSize L)*projectionChange+(G+waveSize L*G+2*waveChange L)*projectionSize)

def logChange (L : ℕ) (b B G : ℝ) :=
  (2*(inversePrice b 24 (2*(B^2+1))*(L:ℝ)^14))*gramChange L G*
    (2*(inversePrice b 24 (2*(B^2+1))*(L:ℝ)^14))

omit [NeZero L] in
theorem waveSize_nonneg (L : ℕ) : 0 ≤ waveSize L := by
  have h := end_pos
  unfold waveSize
  positivity

omit [NeZero L] in
theorem gramChange_nonneg (L : ℕ) (hg : 0 ≤ G) : 0 ≤ gramChange L G := by
  have h1 := waveSize_nonneg L
  have h2 := waveChange_nonneg L
  have h3 := projectionSize_nonneg
  have h4 := projectionChange_nonneg
  unfold gramChange
  positivity

omit [NeZero L] in
theorem logChange_nonneg (L : ℕ) (b B : ℝ) (hg : 0 ≤ G) : 0 ≤ logChange L b B G := by
  unfold logChange
  rw [mul_right_comm]
  exact mul_nonneg (mul_self_nonneg _) (gramChange_nonneg L hg)

theorem wave_size (V : Links m L) (ha : 0 ≤ a) (hl : a*L ≤ nativeRate) (hz : ‖z‖ ≤ 2) :
    Both (weight m a (anchor L) (digits L)) (z • smoothColumn V) (waveSize L) := by
  have hp := end_pos
  exact ((smooth_bound V ha hl).smul z).mono
    ((mul_le_mul_of_nonneg_right hz (by positivity)).trans_eq (by unfold waveSize; ring))

def occupiedMap (V : Links m L) (A : Config m) (k l : ℕ) (z : ℂ)
    (C : Matrix (Node m (Digit L)) (Node m (Digit L)) ℂ) :=
  transfer (z • smoothColumn V) C * pairProjection V A k l

def occupiedGram (V : Links m L) (A : Config m) (k l : ℕ) (z : ℂ)
    (C : Matrix (Node m (Digit L)) (Node m (Digit L)) ℂ) :=
  occupiedMap V A k l z C * (occupiedMap V A k l z C)ᴴ + 1 - chiral m L

def occupiedRoot (V : Links m L) (A : Config m) (k l : ℕ) (z : ℂ)
    (C : Matrix (Node m (Digit L)) (Node m (Digit L)) ℂ) :=
  Real.sqrt (occupiedGram V A k l z C).det.re

theorem occupiedMap_target (V : Links m L) (A : Config m) (k l : ℕ) (z : ℂ)
    (C : Matrix (Node m (Digit L)) (Node m (Digit L)) ℂ) :
    chiral m L * occupiedMap V A k l z C = occupiedMap V A k l z C := by
  rw [occupiedMap,←Matrix.mul_assoc,target_range]

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.waveSize
#print axioms XuGap.MagneticGrid.SignedCell.gramChange
#print axioms XuGap.MagneticGrid.SignedCell.logChange
#print axioms XuGap.MagneticGrid.SignedCell.waveSize_nonneg
#print axioms XuGap.MagneticGrid.SignedCell.gramChange_nonneg
#print axioms XuGap.MagneticGrid.SignedCell.logChange_nonneg
#print axioms XuGap.MagneticGrid.SignedCell.wave_size
#print axioms XuGap.MagneticGrid.SignedCell.occupiedMap
#print axioms XuGap.MagneticGrid.SignedCell.occupiedGram
#print axioms XuGap.MagneticGrid.SignedCell.occupiedRoot
#print axioms XuGap.MagneticGrid.SignedCell.occupiedMap_target

/-!
# The actual paired transfer, including a change of the incoming graph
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

theorem PairData.grams_change
    (h : PairData V A k l (z • smoothColumn V) C F φ b c D E R B δ)
    (h' : PairData V' A' k l (z • smoothColumn V') C' F φ b c D E R B δ)
    (hz : ‖z-1‖ ≤ δ)
    (hf : Height (m*L) (rate L b) f) (hu : ∀ x, ‖u x‖ = 1)
    (hv : Agrees (rate L b) f (face u (charU V.χ (nativeU V.A))) (charU V'.χ (nativeU V'.A)))
    (hc : Agrees (rate L b*L) (onBase f) (face (onBase u) (charU V.χ (nativeU A)))
      (charU V'.χ (nativeU A')))
    (hg : 0 ≤ G) (dc : Both (legWeight (legNode (digits L) f) (legNode (digits L) f))
      (turn (turnNode (digits L) u) (turnNode (digits L) u) C - C') G) :
    let W := occupiedMap V A k l z C
    let W' := occupiedMap V' A' k l z C'
    let v := turnNode (positions L) u
    let w := legWeight (legNode (positions L) f) (legNode (positions L) f)
    Both w (turn v v (occupiedGram V A k l z C)-occupiedGram V' A' k l z C') (gramChange L G) ∧
    Both w (turn v v (Wᴴ*W+1-pairProjection V A k l)-(W'ᴴ*W'+1-pairProjection V' A' k l))
      (gramChange L G+projectionChange) := by
  have hd := (show Uniform _ _ _ _ _ _ _ _ _ from h.small).curvature
  have ha := (h.small.rate h.narrow).1.le
  have hl := (h.small.rate h.narrow).2
  have h2 : ‖z‖ ≤ 2 := by
    have hh := norm_sub_norm_le z (1:ℂ)
    rw [norm_one] at hh
    linarith [h.delta_le]
  have hw := waveSize_nonneg L
  have hx := waveChange_nonneg L
  have hp := pair_size V A k l ha hl hd h.fine h.coarse h.sign
  have hq := pair_size V' A' k l ha hl hd h'.fine h'.coarse h.sign
  have dp := pair_change k l hf ha hl hu hv hc hd h.fine h'.fine h.coarse h'.coarse h.sign
  have hs := wave_size V ha hl h2
  have ht := wave_size V' ha hl h2
  have dr := row_change hf hu hw hx hg hs (h'.graph.mono h.delta_le)
    (wave_change hf ha hl hu hv h2) dc
  have h1 := row_size ha hw hs (h.graph.mono h.delta_le)
  have h3 := row_size ha hw ht (h'.graph.mono h.delta_le)
  exact completed_change hf ha hu (by positivity) (by positivity) h1 h3 hp hq dr dp
    (fun i => retained L i.2.1 i.2.2.2)

theorem PairData.read_change
    (h : PairData V A k l (z • smoothColumn V) C F φ b c D E R B δ)
    (h' : PairData V' A' k l (z • smoothColumn V') C' F φ b c D E R B δ)
    (hz : ‖z-1‖ ≤ δ)
    (hf : Height (m*L) (rate L b) f) (hu : ∀ x, ‖u x‖ = 1)
    (hv : Agrees (rate L b) f (face u (charU V.χ (nativeU V.A))) (charU V'.χ (nativeU V'.A)))
    (hc : Agrees (rate L b*L) (onBase f) (face (onBase u) (charU V.χ (nativeU A)))
      (charU V'.χ (nativeU A')))
    (hg : 0 ≤ G) (dc : Both (legWeight (legNode (digits L) f) (legNode (digits L) f))
      (turn (turnNode (digits L) u) (turnNode (digits L) u) C - C') G)
    (i : Node m (Ambient L)) :
    |(gramLog (occupiedGram V A k l z C) i i).re - (gramLog (occupiedGram V' A' k l z C') i i).re| ≤
      logChange L b B G * Real.exp (-(2*f (place (positions L) i.1 i.2.1))) := by
  obtain ⟨_,h1⟩ := h.comparisons.1
  obtain ⟨_,h2⟩ := h'.comparisons.1
  exact h1.diagonal_change h2 hf hu (gramChange_nonneg L hg)
    (h.grams_change h' hz hf hu hv hc hg dc).1 i

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.PairData.grams_change
#print axioms XuGap.MagneticGrid.SignedCell.PairData.read_change
