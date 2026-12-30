import SignedPressureLift
import SignedPressureKernel

/-!
# Both Gram comparisons from a single projected inverse
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualNativeTorusLift (Torus)
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 170000
variable {m L : ℕ} {I J : Type} {a b δ : ℝ}

variable [NeZero m] [NeZero L] [Fintype I] [DecidableEq I]
variable {V : Links m L} {p : Off L I}
variable {t T c D E B : ℝ} {F G H₀ : Sym I I} {f g h₀ : Extension I I}
variable {X P U : Matrix (Node m I) (Node m I) ℂ}

theorem corner_comparison (h : Uniform L b c t T (envelope D 1) E (2*(B^2+1)) δ)
    (hd : 1 ≤ D) (hv : loops V.A δ) (hi : (Fintype.card I : ℝ)*12 ≤ t)
    (hf : Strip F f c D) (hg : Strip G g c D)
    (hx : Both (weight m (rate L b) p p) (X-lift V p p (coeff F)) (E*δ*(L:ℝ)^18))
    (hp : Both (weight m (rate L b) p p) (P-lift V p p (coeff G)) (E*δ*(L:ℝ)^18))
    (hu : Strip H₀ h₀ c D) (hU : U=lift V p p (coeff H₀))
    (hr : CornerFrame (F*G) H₀ G (B*(L:ℝ)))
    (hiP : P*P=P) (hsP : Pᴴ=P) (hiU : U*U=U) (hsU : Uᴴ=U) :
    let W := X*P
    let W₀ := F*G
    (∃ φ, GramComparison V p (W*Wᴴ+1-U) (W₀*W₀ᴴ+1-H₀) φ
      b c t T (envelope D 1) E (2*(B^2+1)) δ) ∧
    (∃ ψ, GramComparison V p (Wᴴ*W+1-P) (W₀ᴴ*W₀+1-G) ψ
      b c t T (envelope D 1) E (2*(B^2+1)) δ) := by
  intro W W₀
  have hD := zero_le_one.trans hd
  have hDD : 1 ≤ D*D := one_le_mul_of_one_le_of_one_le hd hd
  have h0 : D ≤ envelope D 1 := by unfold envelope; nlinarith [sq_nonneg (D*D)]
  have h1 : D*D ≤ envelope D 1 := by unfold envelope; nlinarith
  have hW := hf.mul hg hD
  have h2 := gram_compare ⟨h.price hf h0,hx⟩ ⟨h.price hg h0,hp⟩ (h.price hW h1)
    h.positive h.direct h.error h.curvature hv h.slots hi hi h.small
  have hX := hW.mul hW.star (zero_le_one.trans hDD)
  have hY := ((hW.star.mul hW (zero_le_one.trans hDD)).add (Strip.one c)).sub hg
  have hX' := (hX.add (Strip.one c)).sub hu
  have hT : W*Wᴴ+1-U-lift V p p (coeff (W₀*W₀ᴴ+1-H₀)) =
      W*Wᴴ-lift V p p (coeff (W₀*W₀ᴴ)) := by
    rw [lift_complete V p (rate_pos h.positive).le (zero_le_one.trans h.slots) hi
      (h.price hX (by unfold envelope; linarith)) (h.price hu h0),hU]
    abel
  have hr1 := regular_twice hr.grams.1 (by positivity)
  have hr2 := regular_twice hr.grams.2 (by positivity)
  rw [←mul_assoc (2:ℝ)] at hr1 hr2
  have hl : D*D*(D*D)+1+D ≤ envelope D 1 := by unfold envelope; linarith
  exact ⟨⟨_,h,hi,hd.trans h0,frame_unit B,hv,hX'.mono hl,hr1,fun x => (hr.positive x).1,
    gram_psd _ _ hiU hsU,by rw [hT]; exact h2.1⟩,
    ⟨_,h,hi,hd.trans h0,frame_unit B,hv,hY.mono hl,hr2,fun x => (hr.positive x).2,
      gram_psd_source _ _ hiP hsP,h2.2⟩⟩

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.corner_comparison

/-!
# The two signed Gram comparisons on the held pair of fields
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualNativeTorusLift (Torus)
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 170000
variable {m L : ℕ} {I J : Type} {a b δ : ℝ}

open XuGap.ActualNativePhysicalSignDefect
variable [NeZero m] [NeZero L] {V : Links m L} {A : Config m}
variable {S : Matrix (Node m Unit) (Node m (Digit L)) ℂ}
variable {C : Matrix (Node m (Digit L)) (Node m (Digit L)) ℂ}
variable {F : Sym Unit (Digit L)} {f : Extension Unit (Digit L)}
variable {D E c R B : ℝ} {k l : ℕ}

theorem PairData.comparisons (h : PairData V A k l S C F f b c D E R B δ) :
    let P := pairProjection V A k l
    let U := chiral m L
    let W := transfer S C * P
    let W₀ := freeTransfer F * pairBand L k l
    (∃ φ, GramComparison V (positions L) (W*Wᴴ+1-U) (W₀*W₀ᴴ+1-mask (retained L)) φ
      b c (24*(L:ℝ)^4) 24 (envelope (cellCap D) 1) (cellError E R) (2*(B^2+1)) δ) ∧
    (∃ ψ, GramComparison V (positions L) (Wᴴ*W+1-P) (W₀ᴴ*W₀+1-pairBand L k l) ψ
      b c (24*(L:ℝ)^4) 24 (envelope (cellCap D) 1) (cellError E R) (2*(B^2+1)) δ) := by
  have hd := (show Uniform _ _ _ _ _ _ _ _ _ from h.small).curvature
  exact corner_comparison h.small (cell_one h.cap) h.fine ambient_slots h.rowStrip h.pairStrip
    h.row h.projection ((mask_strip (retained L) c).mono (cell_one h.cap))
    (lift_mask V (positions L) (retained L)).symm h.frame
    (pair_idem V A k l hd h.fine h.coarse (by linarith [h.sign]))
    (pair_self V A k l) (target_idem m L) (target_self m L)

def logPrice (L : ℕ) (b D E R B δ : ℝ) :=
  (1+2*(2*(inversePrice b 24 (2*(B^2+1))*(L:ℝ)^14))) * Real.log (1+(
    directPrice b 24 (envelope (cellCap D) 1)*(L:ℝ)^12+
    gramCost b (directPrice b 24 (envelope (cellCap D) 1)) (cellError E R)*δ*(L:ℝ)^42+1))

theorem PairData.logs (h : PairData V A k l S C F f b c D E R B δ) :
    let P := pairProjection V A k l
    let U := chiral m L
    let W := transfer S C * P
    let w := weight m (rate L b) (positions L) (positions L)
    Both w (gramLog (W*Wᴴ+1-U)) (logPrice L b D E R B δ) ∧
    Both w (gramLog (Wᴴ*W+1-P)) (logPrice L b D E R B δ) := by
  obtain ⟨⟨_,ht⟩,⟨_,hs⟩⟩ := h.comparisons
  exact ⟨ht.logarithm,hs.logarithm⟩

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.PairData.comparisons
#print axioms XuGap.MagneticGrid.SignedCell.logPrice
#print axioms XuGap.MagneticGrid.SignedCell.PairData.logs

/-!
# Cyclicity of the two real logarithms with the projection complements retained
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualNativeTorusLift (Torus)
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 170000
variable {m L : ℕ} {I J : Type} {a b δ : ℝ}

variable [Fintype I] [DecidableEq I] {X Y W Q P U : Matrix I I ℂ} {t : ℝ}

theorem move_inverse (hu : IsUnit X) (hv : IsUnit Y) (h : X*W = W*Y) :
    Ring.inverse X*W=W*Ring.inverse Y := by
  apply hu.mul_left_cancel
  rw [←Matrix.mul_assoc,Ring.mul_inverse_cancel _ hu,Matrix.one_mul,
    ←Matrix.mul_assoc,h,Matrix.mul_assoc,Ring.mul_inverse_cancel _ hv,Matrix.mul_one]

theorem ray_cycle (hx : X-1 = W*Q) (hy : Y-1 = Q*W)
    (hu : IsUnit (gramSegment t X)) (hv : IsUnit (gramSegment t Y)) :
    (rayOperator X t).trace = (rayOperator Y t).trace := by
  have he : gramSegment t X * W = W * gramSegment t Y := by
    rw [gramSegment_eq,gramSegment_eq,hx,hy,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,
      Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc]
  rw [rayOperator,rayOperator,hx,hy,Matrix.mul_assoc W Q,trace_mul_comm,Matrix.mul_assoc Q,
    move_inverse hu hv he,Matrix.mul_assoc Q]

theorem trace_integral (hx : X.PosSemidef) (hu : IsUnit X) :
    (gramLog X).trace = ∫ t in (0:ℝ)..1, (rayOperator X t).trace := by
  let f := fun i t => rayOperator X t i i
  exact (intervalIntegral.integral_finset_sum (s:=Finset.univ) (f:=f)
    (fun i _ => (ray_entry_cont hx hu i i).intervalIntegrable_of_Icc zero_le_one)).symm

theorem trace_cycle (hx : X-1 = W*Q) (hy : Y-1 = Q*W)
    (hX : X.PosSemidef) (hY : Y.PosSemidef) (hu : IsUnit X) (hv : IsUnit Y) :
    (gramLog X).trace = (gramLog Y).trace := by
  rw [trace_integral hX hu,trace_integral hY hv]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le zero_le_one]
  intro t ht
  exact ray_cycle hx hy (gram_segment_inverse hX hu ht).1 (gram_segment_inverse hY hv ht).1

theorem log_pressure_equal (ht : W*Q=U) (hs : Q*W=P)
    (hX : (W*Wᴴ+1-U).PosSemidef) (hY : (Wᴴ*W+1-P).PosSemidef)
    (hu : IsUnit (W*Wᴴ+1-U)) (hv : IsUnit (Wᴴ*W+1-P)) :
    Real.log (W*Wᴴ+1-U).det.re = Real.log (Wᴴ*W+1-P).det.re := by
  have hx : W*Wᴴ+1-U-1 = W*(Wᴴ-Q) := by rw [Matrix.mul_sub,ht]; abel
  have hy : Wᴴ*W+1-P-1 = (Wᴴ-Q)*W := by rw [Matrix.sub_mul,hs]; abel
  have he := trace_cycle hx hy hX hY hu hv
  rw [gramLog_trace hX hu,gramLog_trace hY hv] at he
  exact Complex.ofReal_injective he

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.move_inverse
#print axioms XuGap.MagneticGrid.SignedCell.ray_cycle
#print axioms XuGap.MagneticGrid.SignedCell.trace_integral
#print axioms XuGap.MagneticGrid.SignedCell.trace_cycle
#print axioms XuGap.MagneticGrid.SignedCell.log_pressure_equal

/-!
# The actual retained rows of the target logarithm
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualNativeTorusLift (Torus)
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 170000
variable {m L : ℕ} {I J : Type} {a b δ : ℝ}

variable [Fintype I] [DecidableEq I] {X Y W Q P U : Matrix I I ℂ} {t : ℝ}

theorem ray_retained (hu : U*U=U) (hw : U*W=W) (t : ℝ) :
    U * rayOperator (W*Wᴴ+1-U) t = rayOperator (W*Wᴴ+1-U) t := by
  have he : W*Wᴴ+1-U-1=W*Wᴴ-U := by abel
  rw [rayOperator,he,←Matrix.mul_assoc,Matrix.mul_sub,←Matrix.mul_assoc,hw,hu]

theorem log_row_zero (f : I → Bool) (hw : diagKeep f*W=W) (i j : I) (hi : f i = false) :
    gramLog (W*Wᴴ+1-diagKeep f) i j = 0 := by
  rw [gramLog,Matrix.of_apply]
  have hz : (∫ _t in (0:ℝ)..1, (0:ℂ)) = 0 := by simp
  refine Eq.trans (intervalIntegral.integral_congr ?_) hz
  intro t _
  dsimp only
  have h := congrArg (fun A : Matrix I I ℂ => A i j) (ray_retained (keep_idem f) hw t)
  dsimp only at h
  rw [keep_mul,hi,if_neg (by decide : ¬false = true)] at h
  exact h.symm

open XuGap.ActualNativePhysicalSignDefect
variable [NeZero m] [NeZero L] {V : Links m L} {A : Config m}
variable {S : Matrix (Node m Unit) (Node m (Digit L)) ℂ}
variable {C : Matrix (Node m (Digit L)) (Node m (Digit L)) ℂ}
variable {F : Sym Unit (Digit L)} {f : Extension Unit (Digit L)}
variable {D E c R B : ℝ} {k l : ℕ}

theorem PairData.pressure (h : PairData V A k l S C F f b c D E R B δ) :
    let P := pairProjection V A k l
    let U := chiral m L
    let W := transfer S C * P
    let Z := W*Wᴴ+1-U
    let Y := Wᴴ*W+1-P
    0 < Real.sqrt Z.det.re ∧ Real.sqrt Z.det.re = Real.sqrt Y.det.re ∧
      Real.log (Real.sqrt Z.det.re) = (∑ i, (gramLog Z i i).re)/2 ∧
      Real.log (Real.sqrt Y.det.re) = (∑ i, (gramLog Y i i).re)/2 := by
  intro P U W Z Y
  obtain ⟨⟨_,ht⟩,⟨_,hs⟩⟩ := h.comparisons
  obtain ⟨_,_,h1,h2,_,_⟩ := h.isomorphism
  have ht0 := (gramLog_det_real ht.actual ht.unit).1
  have hs0 := (gramLog_det_real hs.actual hs.unit).1
  have he : Real.log Z.det.re = Real.log Y.det.re :=
    log_pressure_equal h1 h2 ht.actual hs.actual ht.unit hs.unit
  refine ⟨Real.sqrt_pos.mpr ht0,?_,?_,?_⟩
  · exact congrArg Real.sqrt (Real.log_injOn_pos ht0 hs0 he)
  · rw [Real.log_sqrt ht0.le,ht.logdet]
  · rw [Real.log_sqrt hs0.le,hs.logdet]

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.ray_retained
#print axioms XuGap.MagneticGrid.SignedCell.log_row_zero
#print axioms XuGap.MagneticGrid.SignedCell.PairData.pressure
