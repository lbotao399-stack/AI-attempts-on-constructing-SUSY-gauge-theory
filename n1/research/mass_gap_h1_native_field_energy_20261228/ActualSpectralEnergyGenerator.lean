import XuGap.ActualRapidBandMap
import XuGap.SpectralEnergy

/-! Construct the true spectral Hamiltonian on the rapid-energy domain
by diagonal band columns, with its exact finite-energy first-moment read.
Applied to ActualJointSpectrum this is the actual scaled Hamiltonian. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
section Hamiltonian
variable (T : JointSpectrum H)

def actualEnergyColumn (k : ℕ) : H →L[ℂ] H :=
  T.HP ((k:ℝ)+1) * T.resolution.band k

omit [CompleteSpace H] in
theorem actualEnergyColumn_cost (k : ℕ) : ‖actualEnergyColumn T k‖ ≤ (k:ℝ)+1 := by
  unfold actualEnergyColumn
  exact (norm_mul_le _ _).trans (by
    have h := mul_le_mul (T.HP_bound (by positivity : 0 ≤ (k:ℝ)+1))
      (T.resolution.contract k) (norm_nonneg _) (by positivity)
    simpa using h)

omit [CompleteSpace H] in
theorem actualEnergyColumn_band (j k : ℕ) (v : H) :
    T.resolution.band j (actualEnergyColumn T k v) =
      if j=k then actualEnergyColumn T k v else 0 := by
  have hc : T.resolution.band j * T.HP ((k:ℝ)+1) = T.HP ((k:ℝ)+1) * T.resolution.band j := by
    change T.read (sliceSymbol j)*T.read (fun p => (firstMoment ((k:ℝ)+1) p:ℂ)) =
      T.read (fun p => (firstMoment ((k:ℝ)+1) p:ℂ))*T.read (sliceSymbol j)
    rw [← T.mul (slice_bounded j) (firstMoment_bounded _),← T.mul (firstMoment_bounded _) (slice_bounded j)]
    exact congrArg T.read (funext fun _ => mul_comm _ _)
  unfold actualEnergyColumn
  rw [ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply,hc,ContinuousLinearMap.mul_apply,
    T.resolution.diagonal]
  split
  · rfl
  · rw [map_zero]

def actualEnergyBandMap : ActualRapidBandMap T.resolution where
  column := actualEnergyColumn T
  size := ⟨1,1,by norm_num,fun k => by simpa [add_comm] using actualEnergyColumn_cost T k⟩
  rapid p := by
    refine ⟨1,p+1,by norm_num,fun j k v => ?_⟩
    rw [actualEnergyColumn_band]
    split
    · rename_i h
      subst j
      have h := (actualEnergyColumn T k).le_of_opNorm_le (actualEnergyColumn_cost T k) v
      calc
        _ ≤ (1+(k:ℝ))^p*((k:ℝ)+1)*‖v‖ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left h (by positivity)
        _ = _ := by rw [pow_succ']; ring
    · rw [norm_zero,mul_zero]
      positivity

def actualEnergyGenerator : Module.End ℂ T.resolution.smooth :=
  (actualEnergyBandMap T).linear T.resolution

theorem actualEnergyGenerator_band (k : ℕ) (v : H) :
    (actualEnergyGenerator T ⟨T.resolution.band k v,T.resolution.band_smooth k v⟩ : H) =
      actualEnergyColumn T k (T.resolution.band k v) := by
  exact (actualEnergyBandMap T).value_on_band T.resolution k v

omit [CompleteSpace H] in
theorem actualEnergyColumn_cut (e : ℝ) (k : ℕ) :
    T.cut e * actualEnergyColumn T k = T.HP e * T.resolution.band k := by
  unfold actualEnergyColumn
  rw [← mul_assoc,T.cut_HP]
  change T.read (fun p => (firstMoment (min e ((k:ℝ)+1)) p:ℂ))*T.read (sliceSymbol k) =
    T.read (fun p => (firstMoment e p:ℂ))*T.read (sliceSymbol k)
  rw [← T.mul (firstMoment_bounded _) (slice_bounded k),← T.mul (firstMoment_bounded _) (slice_bounded k)]
  congr 1
  funext p
  by_cases h : p.1 ≤ (k:ℝ)+1
  · simp [firstMoment,le_min_iff,h]
  · simp [sliceSymbol,h]

theorem actualEnergyGenerator_cut (e : ℝ) (x : T.resolution.smooth) :
    T.cut e (actualEnergyGenerator T x) = T.HP e x := by
  let A := actualEnergyBandMap T
  have h := (T.cut e).continuous.continuousAt.tendsto.comp
    (A.value_tendsto T.resolution x)
  have h' := (T.HP e).continuous.continuousAt.tendsto.comp
    (T.resolution.exhaustive x)
  have hEq : ∀ n : ℕ,
      T.cut e (∑ k ∈ Finset.range n, A.column k (T.resolution.band k x)) =
      T.HP e (∑ k ∈ Finset.range n, T.resolution.band k x) := by
    intro n
    rw [map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro k _
    change T.cut e (actualEnergyColumn T k (T.resolution.band k x)) = _
    rw [← ContinuousLinearMap.mul_apply,actualEnergyColumn_cut T e k,ContinuousLinearMap.mul_apply,
      T.resolution.diagonal,if_pos rfl]
  exact tendsto_nhds_unique (h.congr' (Eventually.of_forall hEq)) h'

end Hamiltonian

#print axioms XuGap.actualEnergyColumn_cost
#print axioms XuGap.actualEnergyColumn_band
#print axioms XuGap.actualEnergyGenerator_band
#print axioms XuGap.actualEnergyColumn_cut
#print axioms XuGap.actualEnergyGenerator_cut
end XuGap
