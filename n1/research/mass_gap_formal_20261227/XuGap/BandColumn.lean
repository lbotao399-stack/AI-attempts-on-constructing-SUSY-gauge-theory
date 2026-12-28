import XuGap.BandSmearing

/-!
# Identifying the column on all of the first spectral band

All statements use the original Hilbert space and smooth submodule.
The same short translates, in physical coordinates, give local
closed graphs with the correct adjoint on the vacuum.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
namespace XuGap

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {S : JointSpectrum H} {F : ContinuumFields S.resolution ι}
  {a : ι} {X : ℝ → H →L[ℂ] H} {b : ContDiffBump (0:Spatial)}
  {r : ℝ} {u : ShortSeed r} {C : ℝ} {m : ℕ}
  (A : ∀ e, BandSmearing S F a X b u e) (w : FieldGrowth X 5 C m)

def bandOrbit (w : FieldGrowth X 5 C m) :=
  prepareOrbit (fun e => (A e).average w) (fifthConstant_nonneg w.constant m)

theorem bandOrbit_value (e : GapScale) (t : ℝ) (v : H) :
    (bandOrbit A w).full e t v =
      ((F.smear a (scaledTest e b u.f u.support t)).act (S.lowInput e v) : H) := by
  let T := bandOrbit A w
  have h := (T.sum_cost.of_norm_bounded T.cost (f := fun j => T.block e j t)
    (fun j => T.point e j t)).hasSum.mapL (ContinuousLinearMap.apply ℂ H v)
  have he := (A e).resolve
    ((F.smear a (scaledTest e b u.f u.support t)).act (S.lowInput e v))
  simp_rw [(A e).component] at he
  exact tendsto_nhds_unique h.tendsto_sum_nat he

theorem bandOrbit_local {η : ℝ} {u : ShortSeed (η/4)}
    (A : ∀ e, BandSmearing S F a X b u e) (w : FieldGrowth X 5 C m)
    (ha : F.conjugate a = a) (hg : S.cut 0 F.vacuum = F.vacuum)
    (hη : 0 < η) (hb : b.rOut ≤ η/4) (e : GapScale) :
    LocalTranslates S.resolution.dense (S.cut e) F.vacuum
      (F.tests (localCone (η / e)) (F.parity a)) (η/4) ((bandOrbit A w).full e) := by
  intro t
  let g := scaledTest e b u.f u.support t.val
  have hc := scaledTest_compact e b u.f u.support t.val
  refine ⟨F.smear a g,F.smear_local a g hc (scaledTest_support e hη hb u.support t.property),
    fun v => ?_,?_⟩
  · rw [bandOrbit_value A w e t.val v]
    exact (F.smear a g).closure_act S.resolution.dense (S.lowInput e v)
  · have he : S.lowInput e F.vacuum = F.vacuum :=
      Subtype.ext (S.cut_ground hg e.property.1.le)
    rw [bandOrbit_value A w e t.val F.vacuum,he,
      ← F.real_on_core ha hc (u.profile_real e b t.val)]
    exact (F.smear a g).closure_back S.resolution.dense F.vacuum

theorem bandOrbit_vacuum (hv : StrictVacuum X F.vacuum) (hg : S.cut 0 F.vacuum = F.vacuum) :
    FixedVacuumBound (fun e => (A e).left w) F.vacuum lowScales := by
  intro j
  refine ⟨fun e => ‖fifth X e (1+(j:ℝ)) F.vacuum‖, hv.fixed (by positivity), ?_⟩
  intro e t
  change ‖(A e).point.block j 0 t F.vacuum‖ ≤ _
  rw [(A e).spatial]
  exact spatialAverage_vacuum S b hg e j t

theorem bandOrbit_error (hc : PointCompression S X) (e : GapScale) :
    ‖fifth X e 1 - ((A e).left w).block 0 0 0‖ ≤ 4 * fifthConstant C m * b.rOut := by
  change ‖fifth X e 1 - (A e).point.block 0 0 0‖ ≤ _
  rw [(A e).spatial]
  exact FieldGrowth.spatial_error S w hc b e

#print axioms XuGap.bandOrbit_value
#print axioms XuGap.bandOrbit_local
#print axioms XuGap.bandOrbit_vacuum
#print axioms XuGap.bandOrbit_error

end XuGap
