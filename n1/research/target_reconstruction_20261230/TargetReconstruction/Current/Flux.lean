import TargetReconstruction.Current.Nodes
import TargetReconstruction.Cone.Turn
import TargetReconstruction.Cone.Var

/-!
# Limits of the flux through a small box, as a function of the label

The flux is linear in the label for small boxes, since the correlations are continuous on the faces, and it does not see labels whose field is zero.
-/

namespace TargetReconstruction.Current
open Matrix Complex MeasureTheory Filter Paper Cone Function
open Cone.Turn
open scoped Topology ContDiff
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V} {k : ℕ} {x : Fin k → Space} {u : Fin k → V} {i : Fin k}

/-- The flux of the labels `A` through the small box around `x i` has the limit `L`. -/
def Lim (G : Points V) (x : Fin k → Space) (u : Fin k → V) (i : Fin k) (A : Fin 4 → V) (L : ℂ) : Prop :=
  Tendsto (fun r => fluxOut (fun μ p => G (k+1) (Fin.cons p x) (Fin.cons (A μ) u)) (x i) r) (𝓝[>] 0) (𝓝 L)

theorem face_integrable (E : RightAngles o G) (hx : Injective x) (c : Space) {t : ℝ} {m : Fin 4} (r : ℝ) (h : ∀ p, c + face m t p ∉ Set.range x) (v : V) :
    IntegrableOn (fun p : Fin 3 → ℝ => G (k+1) (Fin.cons (c + face m t p) x) (Fin.cons v u)) (Set.Icc (fun _ => -r) fun _ => r) := by
  refine ContinuousOn.integrableOn_compact isCompact_Icc (Continuous.continuousOn ?_)
  have hf : Continuous fun p : Fin 3 → ℝ => c + face m t p := by
    refine continuous_const.add ((PiLp.continuous_toLp 2 _).comp ?_)
    exact Continuous.finInsertNth m continuous_const continuous_id
  exact continuous_iff_continuousAt.2 fun p =>
    (Variation.smoothInsert (J := fun _ => v) (u := u) E hx (h p) 0).continuousAt.comp (f := fun p : Fin 3 → ℝ => c + face m t p) hf.continuousAt

theorem lin (E : RightAngles o G) (hx : Injective x) (i : Fin k) (a b : ℂ) (A B : Fin 4 → V) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, fluxOut (fun μ p => G (k+1) (Fin.cons p x) (Fin.cons (a • A μ + b • B μ) u)) (x i) r =
      a * fluxOut (fun μ p => G (k+1) (Fin.cons p x) (Fin.cons (A μ) u)) (x i) r + b * fluxOut (fun μ p => G (k+1) (Fin.cons p x) (Fin.cons (B μ) u)) (x i) r := by
  filter_upwards [Frame.avoid x (x i), self_mem_nhdsWithin] with r hr (h0 : 0 < r)
  unfold fluxOut
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have I := fun (t : ℝ) (ht : |t| = r) v => face_integrable (u := u) E hx (x i) (m := m) r (hr m t ht) v
  have hp := fun v => I r (abs_of_pos h0) v
  have hm := fun v => I (-r) (by rw [abs_neg, abs_of_pos h0]) v
  have e : ∀ p, G (k+1) (Fin.cons p x) (Fin.cons (a • A m + b • B m) u) = a * G (k+1) (Fin.cons p x) (Fin.cons (A m) u) + b * G (k+1) (Fin.cons p x) (Fin.cons (B m) u) := fun p => by
    simp only [← Frame.atPoint_eq, map_add, map_smul, smul_eq_mul]
  simp only [e]
  have h := integral_add (((hp (A m)).sub (hm (A m))).const_mul a) (((hp (B m)).sub (hm (B m))).const_mul b)
  simp only [Pi.sub_apply, integral_const_mul] at h
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun p => ?_)) h
  simp only [face]
  ring

theorem Lim.lin (E : RightAngles o G) (hx : Injective x) {A B : Fin 4 → V} {L M : ℂ} (h : Lim G x u i A L) (g : Lim G x u i B M) (a b : ℂ) :
    Lim G x u i (fun μ => a • A μ + b • B μ) (a * L + b * M) :=
  ((h.const_mul a).add (g.const_mul b)).congr' ((Current.lin E hx i a b A B).mono fun _ e => e.symm)

theorem Lim.zero : Lim G x u i (fun _ => (0:V)) 0 := by
  have e : ∀ p, G (k+1) (Fin.cons p x) (Fin.cons 0 u) = 0 := fun p => by rw [← Frame.atPoint_eq, map_zero]
  simp [Lim, fluxOut, e]

theorem Lim.sum (E : RightAngles o G) (hx : Injective x) {ι : Type} (s : Finset ι) (c : ι → ℂ) {A : ι → Fin 4 → V} {L : ι → ℂ} (h : ∀ n, Lim G x u i (A n) (L n)) :
    Lim G x u i (fun μ => ∑ n ∈ s, c n • A n μ) (∑ n ∈ s, c n * L n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Lim.zero
  | insert n s hn ih => simpa [Finset.sum_insert hn] using (h n).lin E hx ih (c n) 1

/-- Labels with the same field have the same flux. -/
theorem Lim.congr (hx : Injective x) {A B : Fin 4 → V} {L : ℂ} (h : Lim G x u i A L) (g : ∀ μ, IsNull G (A μ - B μ)) : Lim G x u i B L := by
  refine Tendsto.congr' ?_ h
  filter_upwards [Frame.avoid x (x i), self_mem_nhdsWithin] with r hr (h0 : 0 < r)
  have e : ∀ μ p, p ∉ Set.range x → G (k+1) (Fin.cons p x) (Fin.cons (A μ) u) = G (k+1) (Fin.cons p x) (Fin.cons (B μ) u) := fun μ p hp => by
    simpa [Fin.update_cons_zero] using Words.eqSlot (g μ) (Fin.cons_injective_iff.2 ⟨hp, hx⟩) 0 (Fin.cons (A μ) u)
  unfold fluxOut
  refine Finset.sum_congr rfl fun m _ => integral_congr_ae (Eventually.of_forall fun p => ?_)
  exact congrArg₂ (· - ·) (e m _ (hr m r (abs_of_pos h0) p)) (e m _ (hr m (-r) (by rw [abs_neg, abs_of_pos h0]) p))

/-- `boxFlux` has the weights outside, `fluxOut` inside of the label. -/
theorem lim_weight {A : Fin 4 → V} {L : ℂ} (h : Tendsto (fun r => boxFlux G A (x i) r x u) (𝓝[>] 0) (𝓝 L)) : Lim G x u i (fun μ => weight μ • A μ) L := by
  refine h.congr fun r => ?_
  have e : ∀ (c : ℂ) p v, G (k+1) (Fin.cons p x) (Fin.cons (c • v) u) = c * G (k+1) (Fin.cons p x) (Fin.cons v u) := fun c p v => by
    rw [← Frame.atPoint_eq, map_smul, smul_eq_mul, Frame.atPoint_eq]
  simp only [boxFlux, fluxOut, e, ← mul_sub, integral_const_mul]
  rfl

end
end TargetReconstruction.Current
