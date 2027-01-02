import WickStrip
import HolomorphicSmear

/-! # Transferring ordered Euclidean identities to the vacuum

The coefficients may depend holomorphically on the time scaling.
This includes the time component of the supercurrent divergence.
Each summand is smeared before the boundary value is taken. -/
namespace Paper.WickStrip
open Filter Set Complex MeasureTheory
open scoped Topology SchwartzMap InnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
local notation "Test" => 𝓢(Space,ℂ)
variable {k : ℕ} {ε : ℝ} {T : QuantumTheory}

def rotatedIntegral (T : QuantumTheory) (l : Fin k → Field) (h : Fin k → Test)
    (ε : ℝ) (z : ℂ) : ℂ :=
  ∫ x : Fin k → Space, (∏ j, h j (x j)) * T.continued l (rotate ε z x)

theorem rotated_holomorphic_radius {R : ℝ} (hR : 0 < R) (hw : IsWightman T) (hε : 0 < ε)
    (l : Fin k → Field) (h : Fin k → Test) (hs : ∀ j x, x ∈ tsupport (h j) → ‖x‖ ≤ R) :
    DifferentiableOn ℂ (rotatedIntegral T l h ε) (strip (ε/R)) := by
  let K := Metric.closedBall (0:Fin k → Space) R
  have hm (z : ℂ) (hz : z ∈ strip (ε/R)) (x : Fin k → Space) (hx : x ∈ K) :
      rotate ε z x ∈ tube k :=
    rotate_mem_radius hR hε hz (by simpa [K,Metric.mem_closedBall] using hx)
  refine holomorphic_smear (strip_open (ε/R)) (isCompact_closedBall (0:Fin k → Space) R)
    (fun z x => (∏ j, h j (x j)) * T.continued l (rotate ε z x)) ?_ ?_ ?_
  · have hc : Continuous (fun p : ℂ × (Fin k → Space) => ∏ j, h j (p.2 j)) :=
      continuous_finsetProd _ fun j _ => (h j).continuous.comp
        ((continuous_apply j).comp continuous_snd)
    exact hc.continuousOn.mul ((hw.analytic l).continuousOn.comp
      (rotated_continuous ε).continuousOn fun p hp => hm p.1 hp.1 p.2 hp.2)
  · intro x hx
    have hprod : DifferentiableOn ℂ (fun _ : ℂ => ∏ j, h j (x j)) (strip (ε/R)) := by
      fun_prop
    exact hprod.mul ((hw.analytic l).comp
      (rotated_differentiable ε x).differentiableOn fun z hz => hm z hz x hx)
  · intro z _ x hx
    suffices hzero : ∏ j, h j (x j) = 0 from by rw [hzero,zero_mul]
    by_contra hn
    apply hx
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hR.le]
    intro j
    apply hs j (x j)
    apply subset_tsupport
    intro hj
    exact hn (Finset.prod_eq_zero (Finset.mem_univ j) hj)

theorem rotated_holomorphic (hw : IsWightman T) (hε : 0 < ε)
    (l : Fin k → Field) (h : Fin k → Test) (hs : ∀ j x, x ∈ tsupport (h j) → ‖x‖ ≤ 1) :
    DifferentiableOn ℂ (rotatedIntegral T l h ε) (strip ε) := by
  simpa only [div_one] using rotated_holomorphic_radius zero_lt_one hw hε l h hs

def orderedIntegral (T : QuantumTheory) (l : Fin k → Field) (h : Fin k → Test)
    (ε t : ℝ) : ℂ :=
  ∫ x : Fin k → Space, (∏ j, h j (x j)) * T.continued l (euclidean (ordered ε t x))

theorem boundary_identity_mixed_radius {R : ℝ} (hR : 0 < R) {ι : Type*} [Fintype ι] {arity : ι → ℕ} (hw : IsWightman T)
    (l : ∀ p, Fin (arity p) → Field) (h : ∀ p, Fin (arity p) → Test)
    (hs : ∀ p j x, x ∈ tsupport (h p j) → ‖x‖ ≤ R)
    (c : ι → ℂ → ℂ) (dc : ∀ p, Differentiable ℂ (c p))
    (he : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),
      ∑ p, c p (t:ℂ) * orderedIntegral T (l p) (h p) ε t = 0) :
    ∑ p, c p I * ⟪T.vacuum,T.word (List.ofFn fun j => (l p j,h p j))
      ⟨T.vacuum,hw.vacuum_mem⟩⟫_ℂ = 0 := by
  have ht (p : ι) : Tendsto (fun ε => c p I * rotatedIntegral T (l p) (h p) ε I)
      (𝓝[>] (0:ℝ)) (𝓝 (c p I * ⟪T.vacuum,T.word (List.ofFn fun j => (l p j,h p j))
        ⟨T.vacuum,hw.vacuum_mem⟩⟫_ℂ)) := by
    simpa only [rotatedIntegral,rotate_I] using
      (hw.boundary (l p) (h p)).2.const_mul (c p I)
  apply tendsto_nhds_unique (tendsto_finsetSum Finset.univ fun p _ => ht p)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [he,self_mem_nhdsWithin] with ε hE hε
  symm
  refine identity (F:=fun z => ∑ p, c p z * rotatedIntegral T (l p) (h p) ε z)
    (div_pos hε hR) (DifferentiableOn.fun_sum fun p _ => (dc p).differentiableOn.mul
      (rotated_holomorphic_radius hR hw hε (l p) (h p) (hs p))) ?_
  filter_upwards [hE] with t hT
  simpa only [rotatedIntegral,orderedIntegral,rotate_real] using hT

theorem boundary_identity_radius {R : ℝ} (hR : 0 < R) {ι : Type*} [Fintype ι] (hw : IsWightman T)
    (l : ι → Fin k → Field) (h : ι → Fin k → Test)
    (hs : ∀ p j x, x ∈ tsupport (h p j) → ‖x‖ ≤ R)
    (c : ι → ℂ → ℂ) (dc : ∀ p, Differentiable ℂ (c p))
    (he : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),
      ∑ p, c p (t:ℂ) * orderedIntegral T (l p) (h p) ε t = 0) :
    ∑ p, c p I * ⟪T.vacuum,T.word (List.ofFn fun j => (l p j,h p j))
      ⟨T.vacuum,hw.vacuum_mem⟩⟫_ℂ = 0 :=
  boundary_identity_mixed_radius (arity:=fun _ => k) hR hw l h hs c dc he

theorem boundary_identity {ι : Type*} [Fintype ι] (hw : IsWightman T)
    (l : ι → Fin k → Field) (h : ι → Fin k → Test)
    (hs : ∀ p j x, x ∈ tsupport (h p j) → ‖x‖ ≤ 1)
    (c : ι → ℂ → ℂ) (dc : ∀ p, Differentiable ℂ (c p))
    (he : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),
      ∑ p, c p (t:ℂ) * orderedIntegral T (l p) (h p) ε t = 0) :
    ∑ p, c p I * ⟪T.vacuum,T.word (List.ofFn fun j => (l p j,h p j))
      ⟨T.vacuum,hw.vacuum_mem⟩⟫_ℂ = 0 :=
  boundary_identity_radius zero_lt_one hw l h hs c dc he

/-- A single identity can combine terms with different numbers of insertions. -/
theorem boundary_identity_mixed {ι : Type*} [Fintype ι] {arity : ι → ℕ} (hw : IsWightman T)
    (l : ∀ p, Fin (arity p) → Field) (h : ∀ p, Fin (arity p) → Test)
    (hs : ∀ p j, HasCompactSupport (h p j))
    (c : ι → ℂ → ℂ) (dc : ∀ p, Differentiable ℂ (c p))
    (he : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),
      ∑ p, c p (t:ℂ) * orderedIntegral T (l p) (h p) ε t = 0) :
    ∑ p, c p I * ⟪T.vacuum,T.word (List.ofFn fun j => (l p j,h p j))
      ⟨T.vacuum,hw.vacuum_mem⟩⟫_ℂ = 0 := by
  have hk : IsCompact (⋃ p, ⋃ j, tsupport (h p j)) :=
    isCompact_iUnion fun p => isCompact_iUnion fun j => hs p j
  obtain ⟨C,hC⟩ := hk.isBounded.exists_norm_le
  refine boundary_identity_mixed_radius (arity:=arity) (R:=max 1 C)
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hw l h ?_ c dc he
  intro p j x hx
  exact (hC x (mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨j,hx⟩⟩)).trans (le_max_right _ _)

theorem boundary_identity_compact {ι : Type*} [Fintype ι] (hw : IsWightman T)
    (l : ι → Fin k → Field) (h : ι → Fin k → Test)
    (hs : ∀ p j, HasCompactSupport (h p j))
    (c : ι → ℂ → ℂ) (dc : ∀ p, Differentiable ℂ (c p))
    (he : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),
      ∑ p, c p (t:ℂ) * orderedIntegral T (l p) (h p) ε t = 0) :
    ∑ p, c p I * ⟪T.vacuum,T.word (List.ofFn fun j => (l p j,h p j))
      ⟨T.vacuum,hw.vacuum_mem⟩⟫_ℂ = 0 :=
  boundary_identity_mixed (arity:=fun _ => k) hw l h hs c dc he

end
end Paper.WickStrip
