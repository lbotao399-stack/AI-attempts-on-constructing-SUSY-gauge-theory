import WilsonBands

/-!
# Scalar distances at integer energies produce one subtraction on all bands
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}

variable {n : ℕ} {X : ℝ → ℝ → H →L[ℂ] H} {O : Fin n → ℝ → H →L[ℂ] H}

def wilsonVacuum (S : JointSpectrum H) (Ω : H) (O : Fin n → ℝ → H →L[ℂ] H)
    (t d : ℝ) : (Fin n → ℂ) →ₗ[ℂ] H where
  toFun u := ∑ i, u i • heatVector S Ω (fun _ => O i) t d
  map_add' := by intro x y; simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by intro c u; simp [Finset.smul_sum,smul_smul]

def wilsonDistance (S : JointSpectrum H) (Ω : H)
    (X : ℝ → ℝ → H →L[ℂ] H) (O : Fin n → ℝ → H →L[ℂ] H) : Prop :=
  ∃ C p : ℝ, 0 ≤ C ∧ 0 < p ∧ ∀ᶠ t in atTop, ∀ᶠ j : ℕ in atTop,
    Metric.infDist (heatVector S Ω X t (j+1))
      (Set.range (wilsonVacuum S Ω O t (j+1))) ≤ C * Real.exp (-p*t)

omit [CompleteSpace H] in
theorem wilson_vacuum_sub (S : JointSpectrum H) (Ω : H)
    (X : ℝ → ℝ → H →L[ℂ] H) (O : Fin n → ℝ → H →L[ℂ] H)
    (c : Fin n → ℝ → ℂ) (t d : ℝ) :
    heatVector S Ω (X - wilsonTerms c O) t d =
      heatVector S Ω X t d - wilsonVacuum S Ω O t d (fun i => c i t) := by
  change _ = _ - ∑ i, c i t • heatVector S Ω (fun _ => O i) t d
  simp only [heatVector,Pi.sub_apply,wilsonTerms,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,map_sum,map_smul,map_sub]

omit [CompleteSpace H] in
theorem wilson_vacuum_cut (hg : S.cut 0 Ω = Ω)
    (ho : ∀ i, heatCompatible S (fun _ => O i)) {t : ℝ} (ht : 0 ≤ t) :
    ∀ i j, 0 < i → i ≤ j → ∀ u, S.cut i (wilsonVacuum S Ω O t j u) =
      wilsonVacuum S Ω O t i u := by
  intro i j hi h u
  change S.cut i (∑ k, u k • heatVector S Ω (fun _ => O k) t j) =
    ∑ k, u k • heatVector S Ω (fun _ => O k) t i
  simp only [map_sum,map_smul,fun k => heat_vector_cut hg (ho k) ht hi h]

theorem wilson_distance_fit (hg : S.cut 0 Ω = Ω)
    (hx : heatCompatible S X) (ho : ∀ i, heatCompatible S (fun _ => O i))
    (dist : wilsonDistance S Ω X O) :
    ∃ (c : Fin n → ℝ → ℂ) (C p : ℝ), 0 ≤ C ∧ 0 < p ∧
      heatBound S Ω (X - wilsonTerms c O) C p := by
  obtain ⟨C,p,hC,hp,h⟩ := dist
  have ex : ∀ᶠ t in atTop, ∃ (u : Fin n → ℂ) (v : H),
      ‖v‖ ≤ (C+1)*Real.exp (-p*t) ∧ ∀ i, 0 < i →
      S.cut i v = heatVector S Ω X t i - wilsonVacuum S Ω O t i u := by
    filter_upwards [h,eventually_ge_atTop 0] with t h ht
    apply wilson_nested_fit (S := S) (fun _ _ hd hk => heat_vector_cut hg hx ht hd hk)
      (wilson_vacuum_cut hg ho ht)
    filter_upwards [h] with j hj
    have e : C * Real.exp (-p*t) < (C+1) * Real.exp (-p*t) :=
      mul_lt_mul_of_pos_right (lt_add_one _) (Real.exp_pos _)
    obtain ⟨_,⟨u,rfl⟩,hu⟩ :=
      (Metric.infDist_lt_iff (Set.range_nonempty _)).mp (hj.trans_lt e)
    rw [dist_eq_norm] at hu
    exact ⟨u,hu.le⟩
  obtain ⟨T,hT⟩ := eventually_atTop.mp ex
  choose! u v h using hT
  refine ⟨fun i t => u t i,C+1,p,by positivity,hp,?_⟩
  filter_upwards [eventually_ge_atTop T] with t ht
  refine ⟨v t,(h t ht).1,fun K hk => ?_⟩
  change _ = heatVector S Ω (X - wilsonTerms (fun i t => u t i) O) t K
  rw [wilson_vacuum_sub]
  exact (h t ht).2 K (zero_lt_one.trans_le hk)

#print axioms XuGap.EnergyUnits.wilson_vacuum_sub
#print axioms XuGap.EnergyUnits.wilson_vacuum_cut
#print axioms XuGap.EnergyUnits.wilson_distance_fit

end EnergyUnits
end XuGap
