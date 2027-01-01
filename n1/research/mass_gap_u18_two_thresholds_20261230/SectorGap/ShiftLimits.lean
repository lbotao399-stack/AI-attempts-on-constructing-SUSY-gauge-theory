import SectorGap.Reprice

/-!
# Transport of the two energy estimates

The normalized vacuum may oscillate under the new subtraction.
Take a further cutoff sequence only inside the estimate. The
unsubtracted ratio and its energy retain the same limits on it.
-/

noncomputable section
open Filter Topology Set LatticeGap LatticeDag.Energy
namespace SectorGap.Subtraction
open EnergyGrid
variable {fam : CouplingFamily} {S T : Disk fam}

theorem Close.move (h : Close S T) :
    ∃ C : ℝ, ∀ i, ∀ x ∈ fam.I, ∀ c H r e, LimitsAt T x i c H r e →
      ∃ d : ℕ → ℕ, StrictMono d ∧ ∃ B, |B-H| ≤ C ∧ LimitsAt S x i (c ∘ d) B r e := by
  obtain ⟨C,u⟩ := h
  refine ⟨C,fun i x hx c H r e t => ?_⟩
  let Δ (n : ℕ) := S.w x i (c n) - T.w x i (c n)
  have b (n : ℕ) : Δ n ∈ Icc (-(C * v S i)) (C * v S i) := abs_le.mp (u x hx i (c n))
  obtain ⟨a,ha,d,hd,lim⟩ := isCompact_Icc.tendsto_subseq b
  have V := volume S i
  have l := EnergyGrid.cut hd t
  refine ⟨d,hd,H + a / v S i,?_,l.pos,?_,l.ratio,l.energy⟩
  · rw [add_sub_cancel_left,abs_div,abs_of_pos V,div_le_iff₀ V]
    exact abs_le.mpr ha
  · have m := ((Real.continuous_exp.tendsto _).comp lim.neg).mul l.vacuum
    have eq : Real.exp (-a) * Real.exp (-(v T i * H)) =
        Real.exp (-(v S i * (H + a / v S i))) := by
      rw [← Real.exp_add,mul_add,mul_div_cancel₀ _ V.ne']
      change Real.exp (-a + -(v S i * H)) = _
      ring_nf
    rw [← eq]
    apply m.congr
    intro n
    change Real.exp (-(S.w x i (c (d n)) - T.w x i (c (d n)))) *
      (Real.exp (-T.w x i (c (d n))) * ZA fam x i (c (d n))) = _
    rw [neg_sub]
    exact (rescale _ _ _).symm

theorem Close.growth (h : Close S T) (g : EnergyGrowth S) : EnergyGrowth T := by
  obtain ⟨D,m⟩ := h.move
  intro η hη
  obtain ⟨C,w⟩ := g η hη
  refine ⟨|C| * Real.exp (η * D),fun i x hx c hc H r e t => ?_⟩
  obtain ⟨d,hd,B,hB,l⟩ := m i x (Ioo_subset_Icc_self hx) c H r e t
  apply le_trans (w i x hx _ (hc.comp hd) B r e l)
  rw [mul_assoc,← Real.exp_add]
  have k : B ≤ D + H := by linarith [(abs_le.mp hB).2]
  exact mul_le_mul (le_abs_self _) (Real.exp_le_exp.mpr (by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left k hη.le)) (Real.exp_pos _).le (abs_nonneg _)

theorem Close.sign (h : Close S T) (g : EnergyNonneg S) : EnergyNonneg T := by
  obtain ⟨D,m⟩ := h.move
  intro K ε he
  filter_upwards [g (K+D) ε he] with i hi
  intro x hx c hc H r e l b
  obtain ⟨d,hd,B,hB,t⟩ := m i x (Ioo_subset_Icc_self hx) c H r e l
  exact hi x hx _ (hc.comp hd) B r e t (by linarith [(abs_le.mp hB).2])

theorem Close.tests (h : Close S T) (s : PartitionSize S) (t : PartitionSize T)
    (u : CouplingRate S) (w : CouplingRate T) (f : FluxNonneg) :
    Tests S ↔ Tests T := by
  rw [tests_iff s u f,tests_iff t w f]
  exact ⟨fun l => ⟨h.twist l.1,h.growth l.2.1,h.sign l.2.2⟩,
    fun l => ⟨h.symm.twist l.1,h.symm.growth l.2.1,h.symm.sign l.2.2⟩⟩

end SectorGap.Subtraction

#print axioms SectorGap.Subtraction.Close.move
#print axioms SectorGap.Subtraction.Close.growth
#print axioms SectorGap.Subtraction.Close.sign
#print axioms SectorGap.Subtraction.Close.tests
