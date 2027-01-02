import PriceSpin
/-! # A compact matrix chart with no link logarithms

The variable is the matrix of the plaquette minus the identity.
It need not be a group logarithm. At fixed spectator links the first
link is affine in this variable. -/
set_option maxHeartbeats 650000
namespace Paper.Occupied
open Function YM YM.WilsonStartup YM.WilsonStartup.Quad
open scoped ContDiff Matrix.Norms.Frobenius
attribute [local instance] Gauge.frobInner
noncomputable section

variable {G : Gauge} {f : ℝ → ℝ}

def priceChart (W : Quad.Space G) (Z : G.Mat) : Quad.Space G :=
  fun i => if i = 0 then (1+Z)*W 3*W 2*star (W 1) else W i

theorem priceChart_smooth (G : Gauge) : ContDiff ℝ ∞ (uncurry (priceChart (G:=G))) := by
  refine contDiff_pi.mpr fun i => ?_
  by_cases hi : i = 0
  · simp only [uncurry,priceChart,if_pos hi]
    have ht : ContDiff ℝ ∞ (fun z : Quad.Space G × G.Mat => star (z.1 1)) :=
      (starL ℝ (A:=G.Mat)).contDiff.comp ((contDiff_apply ..).comp contDiff_fst)
    exact (((contDiff_const.add contDiff_snd).mul
      ((contDiff_apply ..).comp contDiff_fst)).mul
      ((contDiff_apply ..).comp contDiff_fst)).mul ht
  · simp only [uncurry,priceChart,if_neg hi]
    exact (contDiff_apply ..).comp contDiff_fst

theorem priceChart_zero (U : Quad.Group G) :
    readMat (priceChart (mat U) 0) = 1 := by
  let V : Quad.Group G := fun i => if i = 0 then U 3 * U 2 * (U 1)⁻¹ else U i
  have he : priceChart (mat U) 0 = mat V := by
    funext i
    by_cases hi : i = 0
    · simp only [priceChart,if_pos hi,add_zero,one_mul,mat,V,G.mat_mul,G.mat_inv]
    · simp only [priceChart,if_neg hi,mat,V]
  have hV : Quad.read V = 1 := by simp [Quad.read,V,mul_assoc]
  rw [he,read_actual,hV,G.mat_one]

theorem priceChart_actual (U : Quad.Group G) :
    priceChart (mat U) (G.mat (read U)-1) = mat U := by
  funext i
  by_cases hi : i = 0
  · subst i
    have hu : Quad.read U * U 3 * U 2 * (U 1)⁻¹ = U 0 := by simp [Quad.read,mul_assoc]
    have hm := congrArg G.mat hu
    simp only [G.mat_mul,G.mat_inv] at hm
    simp only [priceChart,if_pos rfl,mat]
    rw [add_comm,sub_add_cancel]
    exact hm
  · simp [priceChart,hi]

theorem priceJet_compact (G : Gauge) (hf : ContDiff ℝ ∞ f) (hf0 : f 0 = 0)
    (hf1 : _root_.deriv f 0 = 0) (k : ℕ) (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Quad.Group G) (a : Fin k → Quad.Dir G), ‖a‖ ≤ r →
      ∀ Z : G.Mat, ‖Z‖ ≤ G.colorScale →
        ‖priceJet f (List.ofFn a) (priceChart (mat U) Z)‖ ≤ C * ‖Z‖^(4-k) := by
  let K := Metric.closedBall (0:Fin k → Quad.Dir G) r ×ˢ Set.range (mat (G:=G))
  have hk : IsCompact K := (isCompact_closedBall ..).prod
    (isCompact_range (f:=mat) (by unfold mat; fun_prop))
  let L := fun (a : (Fin k → Quad.Dir G) × Quad.Space G) (Z : G.Mat) =>
    priceJet f (List.ofFn a.1) (priceChart a.2 Z)
  have hL : ContDiff ℝ ∞ (uncurry L) :=
    (priceJet_smooth G hf k).comp (contDiff_fst.fst.prodMk
      ((priceChart_smooth G).comp (contDiff_fst.snd.prodMk contDiff_snd)))
  have hv : ∀ a ∈ K, True → FlatAt (4-k) (L a) 0 := by
    rintro ⟨a,W⟩ ⟨_,U,rfl⟩ _
    have HH := priceJet_flat hf hf0 hf1 (List.ofFn a) (priceChart (mat U))
      ((priceChart_smooth G).comp (contDiff_const.prodMk contDiff_id)) (priceChart_zero U)
    simpa only [List.length_ofFn,L,Function.comp_def] using HH
  obtain ⟨C,hC,H⟩ := smooth_flat_price K hk G.colorScale L hL (fun _ => True) (4-k) hv
  exact ⟨C,hC, fun U a ha => H (a,mat U) ⟨by simpa using ha,Set.mem_range_self _⟩ trivial⟩

theorem priceJet_small (G : Gauge) (hf : ContDiff ℝ ∞ f) (hf0 : f 0 = 0)
    (hf1 : _root_.deriv f 0 = 0) (k : ℕ) (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Quad.Group G) (a : Fin k → Quad.Dir G)
      (t : ℝ), 0 < t → t ≤ 1 → ‖a‖ ≤ t*r → G.chord (read U) ≤ t →
        ‖priceJet f (List.ofFn a) (mat U)‖ ≤ C * t^4 := by
  obtain ⟨C,hC,H⟩ := priceJet_compact G hf hf0 hf1 k r
  have hc := G.colorScale_pos
  refine ⟨C*G.colorScale^(4-k),by positivity,fun U a t ht ht' ha hu => ?_⟩
  let Z := G.mat (read U) - 1
  have hz : ‖Z‖ ≤ t * G.colorScale := (div_le_iff₀ hc).mp hu
  let a' := t⁻¹ • a
  have ha' : ‖a'‖ ≤ r := by
    rw [show a' = t⁻¹ • a from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),
      inv_mul_le_iff₀ ht]
    exact ha
  have h := H U a' ha' Z (hz.trans (mul_le_of_le_one_left hc.le ht'))
  unfold Z at h
  rw [priceChart_actual] at h
  calc
    _ = t^k * ‖priceJet f (List.ofFn a') (mat U)‖ := by
      have hs := priceJet_scale f k a' t (mat U)
      rw [show t • a' = a from smul_inv_smul₀ ht.ne' _] at hs
      rw [hs,norm_mul,Real.norm_of_nonneg (pow_nonneg ht.le _)]
    _ ≤ t^k * (C * (t*G.colorScale)^(4-k)) :=
      mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg Z) hz _) hC.le)) (pow_nonneg ht.le _)
    _ = C * G.colorScale^(4-k) * t^(k+(4-k)) := by rw [pow_add,mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht' (by omega)) (by positivity)

end
end Paper.Occupied
