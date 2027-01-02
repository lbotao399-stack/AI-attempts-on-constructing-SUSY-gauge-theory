import ActualCoarseRadialProtectedChartJan02
import OriginalActualNativeAdjointPathLipschitz851
import Mathlib.Tactic

/-! Original protected local radial segment, not a weak global
field. Actual three-color physical relative coordinates,
literal copied crossing and true fixed fine parent frame.
Uses the actual normalized fundamental physical chord =
operator norm displacement, not a mismatched Frobenius chord.
Native replay pending. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeAdjointPathLipschitz851
  XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851
open scoped BigOperators Matrix Matrix.Norms.L2Operator
noncomputable section

theorem actualPhysicalChordProductAddJan02(u v:SU2):
    chord (u*v)≤chord u+chord v:=by
  rw [←fundamentalChordNorm,←fundamentalChordNorm u,←fundamentalChordNorm v,
    fund_mul]
  rw [show (1:Mat2)-fundamental u*fundamental v=
      (1-fundamental u)+fundamental u*(1-fundamental v) by noncomm_ring]
  exact (norm_add_le _ _).trans (add_le_add_left
    ((norm_mul_le _ _).trans_eq (by rw [fund_norm_one,one_mul])) _)

theorem actualPhysicalChordConjugateLeJan02(u v:SU2):
    chord (u*v*u⁻¹)≤chord v:=by
  rw [←fundamentalChordNorm,←fundamentalChordNorm v,fund_mul,fund_mul]
  have he:(1:Mat2)-fundamental u*fundamental v*fundamental u⁻¹=
      fundamental u*(1-fundamental v)*fundamental u⁻¹:=by
    rw [mul_sub,mul_one,sub_mul,←fund_mul,mul_inv_cancel]
    rfl
  rw [he]
  calc
    _≤‖fundamental u*(1-fundamental v)‖*‖fundamental u⁻¹‖:=norm_mul_le ..
    _=‖fundamental u*(1-fundamental v)‖:=by rw [fund_norm_one,mul_one]
    _≤‖fundamental u‖*‖1-fundamental v‖:=norm_mul_le ..
    _=_:=by rw [fund_norm_one,one_mul]

theorem actualPhysicalChordOneJan02:chord (1:SU2)=0:=by
  rw [←fundamentalChordNorm,show fundamental (1:SU2)=(1:Mat2) from rfl]
  simp

/-- At every real radial s in [-1,1], actual three physical
coordinates each bounded by 2R give physical chord <=6R. -/
theorem actualFrameExpRadialChordCapJan02(v:Fin 3→ℝ)(s R:ℝ)
    (hs:|s|≤1)(hR:0≤R)(h:∀c,|v c|≤2*R):
    chord (actualFrameExpGroup (s • v))≤6*R:=by
  have hh:=actualFrameExpDisplacement (s • v)
  rw [←actualFrameExpGroupMatrix,←norm_sub_rev,fundamentalChordNorm] at hh
  refine hh.trans ?_
  calc
    _≤∑c:Fin 3,2*R:=Finset.sum_le_sum fun c _=>by
      rw [Pi.smul_apply,smul_eq_mul,abs_mul]
      simpa using mul_le_mul hs (h c) (abs_nonneg _) (by norm_num:0≤(1:ℝ))
    _=_:=by simp;ring

variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

theorem actualRadialCoarseFrameChordCapJan02
    (V:Config M.val)(g:Site M.val→SU2)(Cargs:Finset (Link M.val))
    (e:Link M.val)(he:e∈Cargs)(s R:ℝ)(hs:|s|≤1)(hR:0≤R)(hπ:2*R<Real.pi)
    (hr:actualCorrectedAxialRadiusJan02 V g e≤2*R):
    chord (g e.1*actualCorrectedRadialCoarseJan02 V g Cargs s e*
      (g (advance e.1 e.2))⁻¹)≤6*R:=by
  have heq:g e.1*actualCorrectedRadialCoarseJan02 V g Cargs s e*
      (g (advance e.1 e.2))⁻¹=
      actualFrameExpGroup (s • actualOldCompactLogVector432
        (g e.1*V e*(g (advance e.1 e.2))⁻¹)):=by
    simp [actualCorrectedRadialCoarseJan02,he]
    group
  rw [heq]
  apply actualFrameExpRadialChordCapJan02 _ s R hs hR
  intro c
  exact actualProtectedCompactLogCoordCapJan02 _ R hr hπ c

/-- A genuine fine copied crossing sees its one true parent
coarse link; an internal stored fine link is identity after
the same parent's fixed frame. No extra coarse argument. -/
theorem actualCenteredReplicaParentFrameChordCapJan02
    (L:ℕ)(hNM:N.val=L*M.val)(Vr:Config M.val)(g:Site M.val→SU2)
    (e:Link N.val)(R:ℝ)(hR:0≤R)
    (hC:crosses L e.1 e.2→
      chord (g (physicalParent L e.1)*Vr (physicalParent L e.1,e.2)*
        (g (advance (physicalParent L e.1) e.2))⁻¹)≤6*R):
    chord (g (physicalParent L e.1)*centeredReplica (n:=N.val) L Vr e*
      (g (physicalParent L (advance e.1 e.2)))⁻¹)≤6*R:=by
  by_cases hc:crosses L e.1 e.2
  · simpa [centeredReplica,hc,physicalParentAdvance L hNM] using hC hc
  · rw [centeredReplica,if_neg hc,physicalParentAdvance L hNM,if_neg hc,
      mul_one,mul_inv_cancel,actualPhysicalChordOneJan02]
    positivity

/-- The actual fine radial field is the same local relative
exp (or literal inactive identity) times the actual replica
field. Conjugating by the fixed parent frame preserves its
true physical relative chord. Every stored read whose
crossing belongs to the actual coarse profile is controlled. -/
theorem actualRadialFineParentFrameChordCapJan02
    (Uan:Config N.val)(Vr:Config M.val)(g:Site M.val→SU2)
    (L:ℕ)(hNM:N.val=L*M.val)
    (fineRead Fargs:Finset (Link N.val))(a:Link N.val×Fin 3→ℝ)
    (e:Link N.val)(he:e∈fineRead)(s R:ℝ)(hs:|s|≤1)(hR:0≤R)
    (hFine:e∈Fargs→∀c,|a (e,c)|≤2*R)
    (hCoarse:crosses L e.1 e.2→
      chord (g (physicalParent L e.1)*Vr (physicalParent L e.1,e.2)*
        (g (advance (physicalParent L e.1) e.2))⁻¹)≤6*R):
    chord (g (physicalParent L e.1)*
      actualCorrectedRadialFineJan02 Uan Vr L fineRead Fargs a s e*
      (g (physicalParent L (advance e.1 e.2)))⁻¹)≤12*R:=by
  let rel:SU2:=if e∈Fargs then actualFrameExpGroup (s • (fun c=>a (e,c))) else 1
  have hr:chord rel≤6*R:=by
    by_cases ha:e∈Fargs
    · simp only [rel,ha,if_true]
      exact actualFrameExpRadialChordCapJan02 _ s R hs hR (hFine ha)
    · simp [rel,ha,actualPhysicalChordOneJan02]
      positivity
  let G0:=g (physicalParent L e.1)
  let G1:=g (physicalParent L (advance e.1 e.2))
  have heq:G0*actualCorrectedRadialFineJan02 Uan Vr L fineRead Fargs a s e*G1⁻¹=
      (G0*rel*G0⁻¹)*(G0*centeredReplica (n:=N.val) L Vr e*G1⁻¹):=by
    simp only [actualCorrectedRadialFineJan02,he,if_true,rel]
    group
  change chord (G0*actualCorrectedRadialFineJan02 Uan Vr L fineRead Fargs a s e*G1⁻¹)≤_
  rw [heq]
  have h1:chord (G0*rel*G0⁻¹)≤6*R:=(actualPhysicalChordConjugateLeJan02 G0 rel).trans hr
  have h2:chord (G0*centeredReplica (n:=N.val) L Vr e*G1⁻¹)≤6*R:=
    actualCenteredReplicaParentFrameChordCapJan02 L hNM Vr g e R hR hCoarse
  exact (actualPhysicalChordProductAddJan02 _ _).trans (by linarith)

end
end Step17Source.Occupied.Marked
