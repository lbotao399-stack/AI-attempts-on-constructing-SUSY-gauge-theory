import ChargeLimit.SpinShear
import ChargeLimit.InvariantVectors
import ChargeLimit.BoundaryRead

/-! The finite-dimensional translation-invariant subspace is fixed
pointwise by the spin group. We use compactness on a sphere and
conjugation of shears, without a classification of representations. -/
noncomputable section
open Paper Matrix Filter
open scoped Topology
namespace ChargeLimit.Vacua
open Physical Frames Ordered
variable {T : QuantumTheory} (W : SectorBase T)

include W in
lemma spin_mul (A B : Spin) (x : T.H) :
    T.poincare 0 (A*B) x = T.poincare 0 A (T.poincare 0 B x) := by
  have h := W.poincare_mul 0 0 A B
  simp only [WithLp.ofLp_zero,mulVec_zero,WithLp.toLp_zero,add_zero] at h
  rw [h]
  rfl

lemma spin_fixed (A : Spin) (x : Fixed W) : T.poincare 0 A x ∈ Fixed W := by
  intro a
  obtain ⟨b,rfl⟩ := (L A).surjective a
  have h₁ := W.poincare_mul (L A b) 0 1 A
  simp only [WithLp.ofLp_zero,mulVec_zero,WithLp.toLp_zero,add_zero,one_mul] at h₁
  have h₂ := W.poincare_mul 0 b A 1
  rw [zero_add,mul_one] at h₂
  change T.poincare (L A b) A = _ at h₂
  have he : T.poincare (L A b) A x = T.poincare 0 A x := by
    rw [h₂]
    change T.poincare 0 A ((translations W).U b x) = _
    rw [(translations W).fixed_mem]
  exact (congrArg (fun U : T.H ≃ₗᵢ[ℂ] T.H => U x) h₁.symm).trans he

variable [FiniteDimensional ℂ (Fixed W)]

lemma shear_fixed (z : ℂ) (x : Fixed W) : T.poincare 0 (Pauli.shear z) x = x := by
  let B (n : ℕ) := boost (node n) (by exact_mod_cast (node_pos n).ne')
  let v (n : ℕ) : Fixed W := ⟨_,spin_fixed W (B n) x⟩
  have hv : ∀ᶠ n in atTop, v n ∈ Metric.closedBall (0:Fixed W) ‖x‖ := by
    refine Eventually.of_forall fun n => ?_
    rw [Metric.mem_closedBall,dist_zero_right]
    exact ((T.poincare 0 (B n)).norm_map x).le
  obtain ⟨y,_,φ,hφ,hy⟩ := (isCompact_closedBall _ _).tendsto_subseq' (x:=v) hv.frequently
  have ht : Tendsto (fun n => (node (φ n):ℂ)^2*z) atTop (𝓝 0) := by
    have hh := (node_tendsto.mono_right nhdsWithin_le_nhds).comp hφ.tendsto_atTop
    simpa only [Function.comp_def,Complex.ofReal_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,zero_mul] using ((Complex.continuous_ofReal.continuousAt.tendsto.comp hh).pow
        (2:ℕ)).mul_const z
  let A (n : ℕ) := Pauli.shear ((node (φ n):ℂ)^2*z)
  have ha : Tendsto A atTop (𝓝 1) := by
    have he := (shear_cont.tendsto _).comp ht
    rwa [shear_zero] at he
  have hy' : Tendsto (fun n => T.poincare 0 (A n) y) atTop (𝓝 (y:T.H)) := by
    have he := ((W.poincare_continuous (y:T.H)).tendsto (0,1)).comp
      ((tendsto_const_nhds (x:=(0:X))).prodMk_nhds ha)
    rw [W.poincare_one] at he
    exact he
  have hm : Tendsto (fun n => (v (φ n):T.H)) atTop (𝓝 (y:T.H)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hy
  have hb (n : ℕ) : dist (T.poincare 0 (Pauli.shear z) x) (x:T.H) ≤
      dist (v (φ n):T.H) (y:T.H) + dist (T.poincare 0 (A n) y) (v (φ n):T.H) := by
    rw [← (T.poincare 0 (B (φ n))).isometry.dist_eq,← spin_mul W,contract_shear,spin_mul W]
    apply (dist_triangle _ (T.poincare 0 (A n) y) _).trans
    rw [(T.poincare 0 (A n)).isometry.dist_eq]
  have hn := le_of_tendsto_of_tendsto' tendsto_const_nhds
    ((hm.dist tendsto_const_nhds).add (hy'.dist hm)) hb
  rw [dist_self,add_zero] at hn
  exact dist_le_zero.mp hn

end ChargeLimit.Vacua
