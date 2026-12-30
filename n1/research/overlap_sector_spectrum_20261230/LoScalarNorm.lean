import LoSeparate

/-!
# Scalar continuity on a word gives norm continuity of its orbit
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
namespace LorentzRaw
variable {T : Theory} {W : Type} {P : Words T W} {K : ℝ → T.H →L[ℂ] T.H}
variable {w : W}

theorem scalar_norm (m : Motions P) (f : Functional P K)
    (u : ∀ᶠ s : ℝ in 𝓝 0, Positive P (P.turn s w)) :
    ContinuousAt (fun s => P.val (P.turn s w)) 0 := by
  have h : Positive P w := by simpa only [m.turn_zero] using u.self_of_nhds
  let k := fun s => (P.kernel (P.mirror w) (P.turn s w)).re
  let q := fun s => Real.sqrt (‖P.val w‖^2 - 2*k s + k (s+s))
  have c : ContinuousAt k 0 := Complex.continuous_re.continuousAt.comp (f.regular w h)
  have a : ContinuousAt (fun s => k (s+s)) 0 :=
    c.comp_of_eq (continuousAt_id.add continuousAt_id) (zero_add 0)
  have b : ContinuousAt q 0 :=
    Real.continuous_sqrt.continuousAt.comp
      ((continuousAt_const.sub (continuousAt_const.mul c)).add a)
  have r : Tendsto (fun s : ℝ => s+s) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_id'.add continuous_id').tendsto (0:ℝ)
  have e : (fun s => ‖P.val (P.turn s w) - P.val w‖) =ᶠ[𝓝 0] q := by
    filter_upwards [u,r.eventually u] with s i j
    have w' : Positive P (P.turn s (P.turn s w)) := by rw [m.turn_add]; exact j
    have z := symmetry m f h i i w'
    rw [m.turn_add] at z
    dsimp only [q,k]
    rw [← f.pair w _ h i,← f.pair w _ h j,z,norm_sub_rev,← Real.sqrt_sq (norm_nonneg _),
      norm_sub_sq (𝕜 := ℂ),norm_sq_eq_re_inner (𝕜 := ℂ) (P.val (P.turn s w))]
    rfl
  change Tendsto _ (𝓝 0) (𝓝 (P.val (P.turn 0 w)))
  rw [m.turn_zero,tendsto_iff_norm_sub_tendsto_zero]
  have z : q 0 = 0 := by simpa only [m.turn_zero,sub_self,norm_zero] using e.self_of_nhds.symm
  exact (show Tendsto q (𝓝 0) (𝓝 0) by simpa only [z] using b.tendsto).congr' e.symm

theorem scalar_local (m : Motions P) (f : Functional P K)
    {t : ℝ} (u : ∀ᶠ s : ℝ in 𝓝 t, Positive P (P.turn s w)) :
    ContinuousAt (fun s => P.val (P.turn s w)) t := by
  have a : Tendsto (fun s : ℝ => s+t) (𝓝 0) (𝓝 t) := by
    simpa using (continuous_id'.add continuous_const : Continuous (fun s => s+t)).tendsto 0
  have e : ∀ᶠ s : ℝ in 𝓝 0, Positive P (P.turn s (P.turn t w)) := by
    filter_upwards [a.eventually u] with s h
    rwa [m.turn_add]
  have c := scalar_norm m f e
  have d : ContinuousAt (fun s : ℝ => s-t) t := by fun_prop
  simpa only [Function.comp_def,m.turn_add,sub_add_cancel] using c.comp_of_eq d (sub_self t)

#print axioms LorentzRaw.scalar_norm
#print axioms LorentzRaw.scalar_local
end LorentzRaw
