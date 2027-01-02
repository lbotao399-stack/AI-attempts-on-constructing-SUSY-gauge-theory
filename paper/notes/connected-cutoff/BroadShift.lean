import BroadWindow

/-! # Moving reflection at a fixed period from bounds on fixed tests

The compact set may lie inside any chosen open chart. No ordering
of the times inside either half is required. Passing to a tail of
the sampling sequence keeps every translate in the prescribed chart.
-/
namespace Paper.Reflection
open Filter
open scoped SchwartzMap Topology lp
noncomputable section
variable {k : ℕ} (N : ℕ → ℕ+) (a β : ℕ → ℝ) (w : SU2 → ℝ)
    (Z : ℕ → Matrix Field Field ℂ) (l : Fin k → Field)
    (F : 𝓢(Fin k → Space,ℂ)) (v : Fin k → Space)
    {K : Set (Fin k → Space)} (hc : IsCompact K)
    (h : ∀ φ : 𝓢(Fin k → Space,ℂ), tsupport φ ⊆ K →
      ∃ C : ℝ, ∀ n, ‖latticeCorrelation (N:=N n) (a n) (β n) w (Z n) l φ‖ ≤ C)

include hc h in
theorem broad_shift_bound (ha : ∀ n, 0 < a n)
    (h0 : Function.support F ⊆ K)
    (hs : ∀ i, Function.support (fun y => F (y + a i • v)) ⊆ K) :
    ∃ C : ℝ, ∀ n,
      ‖latticeCorrelation (N:=N n) (a n) (β n) w (Z n) l (fun y => F (y + a n • v)) -
        latticeCorrelation (N:=N n) (a n) (β n) w (Z n) l F‖ ≤ a n * C := by
  let T := latticeShiftFunctional N a β w Z l F v
  have hb (z : ℓ¹(ℕ,ℂ)) : ∃ C : ℝ, ∀ n, ‖T n z‖ ≤ C := by
    have ht := shiftEvaluation_tsupport F v a hc h0 hs z
    have hk : HasCompactSupport (fun y => shiftEvaluation F v a y z) :=
      hc.of_isClosed_subset (isClosed_tsupport _) ht
    obtain ⟨C,hC⟩ := h (hk.toSchwartzMap (shiftEvaluation_smooth F v a z)) ht
    refine ⟨C,fun n => ?_⟩
    unfold T
    rw [latticeShiftFunctional_apply]
    exact hC n
  obtain ⟨C,hC⟩ := banach_steinhaus (g:=T) hb
  refine ⟨C,fun n => ?_⟩
  have hn := (T n).le_opNorm (lp.single 1 n 1)
  unfold T at hn
  rw [latticeShiftFunctional_single,lp.norm_single zero_lt_one,norm_one,mul_one,
    norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (ha n).le] at hn
  exact (inv_mul_le_iff₀ (ha n)).mp (hn.trans (hC n))

include hc h in
theorem broad_shift_limit (ha : ∀ n, 0 < a n) (hz : Tendsto a atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η)
    (hs : ∀ t ∈ Set.Icc 0 η, Function.support (fun y => F (y + t • v)) ⊆ K) :
    Tendsto (fun n =>
      latticeCorrelation (N:=N n) (a n) (β n) w (Z n) l (fun y => F (y + a n • v)) -
      latticeCorrelation (N:=N n) (a n) (β n) w (Z n) l F) atTop (𝓝 0) := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 (hz.eventually (gt_mem_nhds hη))
  have h0 : Function.support F ⊆ K := by simpa using hs 0 ⟨le_rfl,hη.le⟩
  obtain ⟨C,hC⟩ := broad_shift_bound (fun n => N (n+m)) (fun n => a (n+m))
    (fun n => β (n+m)) w (fun n => Z (n+m)) l F v hc
    (fun φ hφ => by
      obtain ⟨B,hB⟩ := h φ hφ
      exact ⟨B,fun n => hB (n+m)⟩)
    (fun n => ha (n+m)) h0 (fun i => hs _ ⟨(ha (i+m)).le,(hm _ (Nat.le_add_left m i)).le⟩)
  refine (tendsto_add_atTop_iff_nat m).mp (squeeze_zero_norm hC ?_)
  simpa only [zero_mul] using ((tendsto_add_atTop_iff_nat m).mpr hz).mul_const C

end
end Paper.Reflection
