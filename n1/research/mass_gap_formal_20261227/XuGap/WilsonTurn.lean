import XuGap.KernelVariation
import XuGap.PointTurn

/-!
# Passing the Lorentz transformation through the common finite part

The two weighted expansions can have different scalar functions,
different field counts and different energy powers.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Classical
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {S : JointSpectrum H} {e : GapScale} {b c d : ℝ}
  {u v : H} {D Y : ℝ → H →L[ℂ] H}
variable {L : Type} [Group L] [TopologicalSpace L] {A : LorentzAction S L} {g : L} {z : ℂ}

theorem WilsonWord.two_maps {E V W : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedSpace ℝ W] [CompleteSpace W] (a : WilsonWord E) (b : WilsonWord V) (P : FinitePart)
    (f : E →L[ℂ] W) (k : V →L[ℂ] W)
    (h : ∀ t, 0 ≤ t → f (a.field t) = k (b.field t)) :
    f (a.integrated P) = k (b.integrated P) := by
  refine ((a.radial P).map f).unique (((b.radial P).map k).congr ?_)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [← k.intervalIntegral_comp_comm (b.field_local ht),
    ← f.intervalIntegral_comp_comm (a.field_local ht)]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le ht] at hx
  exact (h _ hx.1).symm

def pairFunctional (u v : H) : (H →L[ℂ] H) →L[ℂ] ℂ where
  toFun D := ⟪u,D v⟫_ℂ
  map_add' _ _ := by rw [ContinuousLinearMap.add_apply,inner_add_right]
  map_smul' _ _ := by rw [ContinuousLinearMap.smul_apply,inner_smul_right]; rfl
  cont := continuous_const.inner (𝕜 := ℂ) (continuous_id.clm_apply continuous_const)

variable [CompleteSpace H]

theorem WilsonWord.turn (U V : WilsonWord (H →L[ℂ] H)) (P : FinitePart) {m n : ℕ}
    (h : ∀ t, 0 ≤ t → SliceTurn A g physicalUnit z
      (S.restore m (U.field t)) (S.restore n (V.field t))) :
    SliceTurn A g physicalUnit z (S.restore m (U.integrated P)) (S.restore n (V.integrated P)) := by
  intro b c u v hb hc hu hv wu wv
  exact V.two_maps U P ((pairFunctional ((A.motion g).W u) ((A.motion g).W v)).comp
    (S.restoreAt n c)) (z • (pairFunctional u v).comp (S.restoreAt m b))
    (fun t ht => h t ht hb hc hu hv wu wv)

#print axioms XuGap.WilsonWord.two_maps
#print axioms XuGap.WilsonWord.turn

end XuGap
