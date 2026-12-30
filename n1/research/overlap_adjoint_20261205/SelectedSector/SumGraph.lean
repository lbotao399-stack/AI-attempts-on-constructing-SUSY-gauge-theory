import SelectedSector.ChargeGraph

/-! The domain of the closed Hermitian charge is precisely the
intersection of the two closed chiral domains. The two graph images
are orthogonal, including outside the smooth core. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} {d e : ℝ}
variable {ι L : Type} [Group L] [TopologicalSpace L] [CompleteSpace H]
    (Z : ContinuumSector S L ι)

omit [CompleteSpace H] [InnerProductSpace ℂ H] in
theorem part_cauchy {f g : ℕ → H} (hg : CauchySeq g)
    (h : ∀ n m, ‖f n - f m‖^2 ≤ ‖g n - g m‖^2) : CauchySeq f := by
  apply Metric.cauchySeq_iff.mpr
  intro ε he
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hg ε he
  refine ⟨N,fun n hn m hm => ?_⟩
  have h₁ := hN n hn m hm
  rw [dist_eq_norm] at h₁ ⊢
  exact lt_of_le_of_lt (le_of_sq_le_sq (h n m) (norm_nonneg _)) h₁

theorem charge_parts (u : WeylPair) (x y : H) :
    ((hermitian Z u).closure S.resolution.dense).Rel x y ↔
      ∃ p q : H, ((chiral Z u).closure S.resolution.dense).Rel x p ∧
        ((chiral Z u).reverse.closure S.resolution.dense).Rel x q ∧ p + q = y := by
  constructor
  · intro h
    let v := fun n : ℕ => Z.energy.core (Nat.cast_nonneg (α:=ℝ) n) x
    let p := fun n => (Z.coreQ u (v n):H)
    let q := fun n => (Z.coreBar u (v n):H)
    have hb (n : ℕ) : p n + q n = S.cut n y :=
      graph_cut Z.energy (hermitian Z u) (fun h => real_charge_cut Z h u) h (Nat.cast_nonneg n)
    have ht := (S.cut_tendsto y).congr' (Eventually.of_forall fun n => (hb n).symm)
    have hq (n m : ℕ) : ‖p n - p m‖^2 ≤ ‖p n + q n - (p m + q m)‖^2 := by
      rw [add_sub_add_comm]
      have hv := real_charge_square Z u (v n - v m)
      rw [map_sub,map_sub] at hv
      exact (le_add_of_nonneg_right (sq_nonneg _)).trans hv.ge
    obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete (part_cauchy ht.cauchySeq hq)
    have hc : Tendsto q atTop (𝓝 (y-a)) := by
      apply (ht.sub ha).congr'
      exact Eventually.of_forall fun n => add_sub_cancel_left _ _
    exact ⟨a,y-a,FieldGraph.limit_pair _ (S.cut_tendsto x) ha (fun n =>
      (chiral Z u).closure_act _ (v n)),FieldGraph.limit_pair _ (S.cut_tendsto x) hc (fun n =>
      (chiral Z u).reverse.closure_act _ (v n)),add_sub_cancel _ _⟩
  rintro ⟨p,q,h,k,rfl⟩
  apply (charge_graph Z u x _).mpr
  intro e he
  rw [map_add,(Z.spin_on u he x).1,(Z.spin_on u he x).2]
  exact congrArg₂ (· + ·) (graph_cut Z.energy (chiral Z u) (fun h => chiral_cut Z u h) h he)
    (graph_cut Z.energy (chiral Z u).reverse (fun h => antichiral_cut Z u h) k he)

theorem parts_orthogonal (u : WeylPair) {x p q : H}
    (h : ((chiral Z u).closure S.resolution.dense).Rel x p)
    (k : ((chiral Z u).reverse.closure S.resolution.dense).Rel x q) : ⟪p,q⟫_ℂ = 0 := by
  apply tendsto_nhds_unique ((S.cut_tendsto p).inner (𝕜:=ℂ) (S.cut_tendsto q))
  apply tendsto_const_nhds.congr'
  apply Eventually.of_forall
  intro n
  have he := Nat.cast_nonneg (α:=ℝ) n
  change 0 = ⟪S.cut n p,S.cut n q⟫_ℂ
  rw [←graph_cut Z.energy (chiral Z u) (fun h => chiral_cut Z u h) h he,
    ←graph_cut Z.energy (chiral Z u).reverse (fun h => antichiral_cut Z u h) k he]
  have h₀ : Z.coreBar u * Z.coreBar u = 0 := homogeneous_zero _ Z.fields.susy.bb _
  change 0 = ⟪Z.coreQ u (Z.energy.core he x),Z.coreBar u (Z.energy.core he x)⟫_ℂ
  rw [Z.core_pair,←Module.End.mul_apply,h₀,LinearMap.zero_apply,inner_zero_right]

#print axioms XuGap.SelectedSector.part_cauchy
#print axioms XuGap.SelectedSector.charge_parts
#print axioms XuGap.SelectedSector.parts_orthogonal
end XuGap.SelectedSector
