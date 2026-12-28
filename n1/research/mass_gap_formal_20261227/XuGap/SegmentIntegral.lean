import XuGap.SegmentTurn

/-!
# Moving an integrated Wilson expansion to a physical cut

We assume the expansion of the values alone and only on the real
spacelike ray. No derivative of the Wilson remainder is needed.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)

variable {X} {e : GapScale} {r R : ℝ} {p : Bool} {D Y : ℝ → H →L[ℂ] H}
   {m : ℕ} {C : ℝ}
variable {u v : WeylPair} {j : ℝ} {B W : ℝ → H →L[ℂ] H}

def WilsonAlong (S : JointSpectrum H) (m : ℕ) (U : WilsonWord (H →L[ℂ] H))
    (M : ℝ → ℝ → H →L[ℂ] H) :=
  ∀ c, 0 < c → ∀ t, 0 ≤ t → S.restore m (U.field t) c = M c (-t)

variable {U V : WilsonWord (H →L[ℂ] H)} {M N : ℝ → ℝ → H →L[ℂ] H}
  {n : ℕ} {c : ℝ} {T : SpinFrame X u v}

theorem WilsonAlong.radial (h : WilsonAlong S m U M) (P : FinitePart) (hc : 0 < c) :
    P.HasValue (fun t => ∫ w in (-t)..(0:ℝ), M c w) (S.restore m (U.integrated P) c) := by
  apply ((U.radial P).map (S.restoreAt m c)).congr
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [← (S.restoreAt m c).intervalIntegral_comp_comm (U.field_local ht)]
  have k : (∫ w in (0:ℝ)..t, M c (-w)) = ∫ w in (-t)..(0:ℝ), M c w := by
    rw [intervalIntegral.integral_comp_neg,neg_zero]
  rw [← k]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le ht] at hx
  exact h c hc x hx.1

theorem WilsonAlong.local_inner (h : WilsonAlong S m U M)
    (P : FinitePart) (hu : spinRay u 0 = 1)
    (a : ∀ t, 0 ≤ t → InnerApprox X r u (fun c => M c (-t))) :
    InnerLimit X r u (S.restore m (U.integrated P)) := by
  apply U.local_inner P hu
  exact fun t ht => (a t ht).congr (fun c hc => (h c hc t ht).symm)

theorem WilsonAlong.turn (h : WilsonAlong S m U M) (k : WilsonAlong S n V N)
    (P : FinitePart)
    (a : ∀ t, 0 ≤ t → T.unitTurn j (fun c => M c (-t)) (fun c => N c (-t))) :
    T.unitTurn j (S.restore m (U.integrated P)) (S.restore n (V.integrated P)) := by
  apply T.unit_integral U V P
  intro t ht E b c i l hb hc hi hl wi wl
  exact SliceTurn.congr (a t ht E) (fun d hd => (h d hd t ht).symm)
    (fun d hd => (k d hd t ht).symm) hb hc hi hl wi wl

#print axioms XuGap.WilsonAlong.radial
#print axioms XuGap.WilsonAlong.local_inner
#print axioms XuGap.WilsonAlong.turn

end XuGap
