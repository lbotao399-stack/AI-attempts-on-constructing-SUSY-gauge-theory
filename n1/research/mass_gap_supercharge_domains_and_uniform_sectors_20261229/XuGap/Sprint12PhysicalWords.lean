import XuGap.Sprint12RootDomain

/-!
# The joint graph from a possibly non-injective raw OS word map

Only order two of OriginalWordGraphDense851 is needed. The charge
approximations are conclusions, not extra hypotheses on the words.
-/
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap.Sprint12
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (T : JointSpectrum H) (S : Superalgebra T.resolution.smooth)
  (g : IsTranslationGenerator T 0 (S.P 0))

local notation "D" => T.resolution.smooth
local notation "p₂" => T.resolution.pieces.p 2

include g

theorem bandEnergy (x : D) (j : ℕ) :
    (⟪T.resolution.band j x,(S.P 0 x : H)⟫_ℂ).re ≤
      (p₂ x)^2 * (1 / (1+(j:ℝ))^2) := by
  let B := T.resolution.band j
  let e := (j:ℝ)+1
  have he : 0 ≤ e := by unfold e; positivity
  have proj : T.cut e (B x) = B x := by
    change (T.read (energySymbol e) * T.read (sliceSymbol j)) x = _
    rw [← T.mul (energySymbol_bounded e) (slice_bounded j)]
    have eq : (fun p => energySymbol e p * sliceSymbol j p) = sliceSymbol j := by
      funext p
      by_cases h : p.1 ≤ e
      · simp [energySymbol,h]
      · simp [sliceSymbol, show ¬p.1 ≤ (j:ℝ)+1 from h]
    rw [eq]
    rfl
  have comm : Commute B (T.HP e) := by
    change T.read (sliceSymbol j) * T.read (fun p => (firstMoment e p : ℂ)) =
      T.read (fun p => (firstMoment e p : ℂ)) * T.read (sliceSymbol j)
    rw [← T.mul (slice_bounded j) (firstMoment_bounded e),
      ← T.mul (firstMoment_bounded e) (slice_bounded j)]
    exact congrArg T.read (funext fun _ => mul_comm _ _)
  have herm (u v : H) : ⟪B u,v⟫_ℂ = ⟪u,B v⟫_ℂ := by
    have hs : (fun p => star (sliceSymbol j p)) = sliceSymbol j := by
      funext p
      unfold sliceSymbol
      split <;> simp
    exact (T.starLaw (slice_bounded j) u v).trans (by rw [hs]; rfl)
  have idem : B (B x) = B x := by simpa [B] using T.resolution.diagonal j j x
  have eq : ⟪B x,(S.P 0 x : H)⟫_ℂ = ⟪B x,T.HP e (B x)⟫_ℂ := by
    calc
      _ = ⟪T.cut e (B x),(S.P 0 x : H)⟫_ℂ := by rw [proj]
      _ = ⟪B (B x),T.HP e x⟫_ℂ := by rw [(T.cut_band e).hermitian,g.energy e he,idem]
      _ = _ := by rw [herm,← ContinuousLinearMap.mul_apply,comm.eq,ContinuousLinearMap.mul_apply]
  have dom : e^2 * ‖B x‖ ≤ p₂ x := by
    unfold e
    rw [add_comm]
    exact T.resolution.pieces.dom 2 j x
  change (⟪B x,(S.P 0 x : H)⟫_ℂ).re ≤ _
  rw [eq]
  refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left ((T.HP e).le_of_opNorm_le (T.HP_bound he) (B x))
      (norm_nonneg _)).trans ?_))
  rw [add_comm (1 : ℝ), ← mul_div_assoc, mul_one]
  change ‖B x‖ * (e * ‖B x‖) ≤ (p₂ x)^2 / e^2
  have e1 : 1 ≤ e := by unfold e; simp
  rw [le_div_iff₀ (by positivity : 0 < e^2)]
  calc
    _ = e^3 * ‖B x‖^2 := by ring
    _ ≤ e^4 * ‖B x‖^2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ e1 (by decide : 3 ≤ 4)) (sq_nonneg _)
    _ = (e^2 * ‖B x‖)^2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) dom _

theorem wordFormBound (x : D) : (⟪x,S.P 0 x⟫_ℂ).re ≤ 2 * (p₂ x)^2 := by
  have ht : Tendsto (fun n : ℕ =>
      ⟪∑ j ∈ Finset.range n, T.resolution.band j x,(S.P 0 x : H)⟫_ℂ) atTop
      (𝓝 ⟪x,S.P 0 x⟫_ℂ) := (T.resolution.exhaustive x).inner tendsto_const_nhds
  apply le_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp ht)
  filter_upwards with n
  change (⟪∑ j ∈ Finset.range n, T.resolution.band j x,(S.P 0 x : H)⟫_ℂ).re ≤ _
  rw [sum_inner,Complex.re_sum]
  exact (Finset.sum_le_sum fun j _ => bandEnergy T S g x j).trans (band_series (sq_nonneg _) n)

theorem wordChargeBound (x : D) (k : Index) : ‖realQ S k x‖ ≤ 4 * p₂ x := by
  have h := Finset.single_le_sum (f := fun i => ‖realQ S i x‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  rw [coreCost] at h
  have h0 : 0 ≤ p₂ x := apply_nonneg _ _
  refine le_of_sq_le_sq (h.trans ?_) (by positivity)
  exact (mul_le_mul_of_nonneg_left (wordFormBound T S g x) (by norm_num : (0:ℝ) ≤ 8)).trans_eq
    (by ring)

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable (L : V →ₗ[ℂ] T.resolution.smooth) (F : V → Index → H)
variable
  (matchWord : ∀ w k, F w k = (realQ S k (L w) : H))
  (approx : ∀ x : T.resolution.smooth, ∃ u : ℕ → LinearMap.range L,
    Tendsto (fun n : ℕ => T.resolution.pieces.p 2 ((u n).val - x)) atTop (𝓝 0))
include matchWord approx

theorem wordClosure :
    closure (Set.range fun w => ((L w : H),F w)) = closure (coreColumn S) := by
  apply le_antisymm
  · apply closure_mono
    rintro _ ⟨w,rfl⟩
    exact ⟨L w,Prod.ext rfl (funext fun k => (matchWord w k).symm)⟩
  refine closure_minimal ?_ isClosed_closure
  rintro _ ⟨x,rfl⟩
  obtain ⟨u,hu⟩ := approx x
  let v : ℕ → D := fun n => (u n).val
  have hx : Tendsto (fun n => (v n : H)) atTop (𝓝 (x : H)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun n => 2 * p₂ (v n - x)) (fun _ => norm_nonneg _)
      (fun n => T.resolution.norm_bound (v n - x)) ?_
    simpa using hu.const_mul 2
  have hy : Tendsto (fun n k => (realQ S k (v n) : H)) atTop
      (𝓝 (fun k => (realQ S k x : H))) := by
    apply tendsto_pi_nhds.mpr
    intro k
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun n => 4 * p₂ (v n - x)) (fun _ => norm_nonneg _) (fun n => ?_) ?_
    · rw [← Submodule.coe_sub, ← map_sub]
      exact wordChargeBound T S g _ k
    · simpa using hu.const_mul 4
  refine mem_closure_of_tendsto (hx.prodMk_nhds hy) ?_
  filter_upwards with n
  obtain ⟨w,hw⟩ : ∃ w, L w = v n := (u n).property
  exact ⟨w,Prod.ext (congrArg Subtype.val hw) (funext fun k => by
    change F w k = (realQ S k (v n) : H)
    rw [matchWord,hw])⟩

theorem wordGraph [CompleteSpace H] (x : H) (y : Index → H) :
    (x,y) ∈ closure (Set.range fun w => ((L w : H),F w)) ↔ column S x y := by
  rw [wordClosure T S g L F matchWord approx]
  exact jointClosure S g.cutoff x y

end XuGap.Sprint12

#print axioms XuGap.Sprint12.bandEnergy
#print axioms XuGap.Sprint12.wordFormBound
#print axioms XuGap.Sprint12.wordChargeBound
#print axioms XuGap.Sprint12.wordClosure
#print axioms XuGap.Sprint12.wordGraph
