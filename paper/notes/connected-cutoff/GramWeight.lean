import GramCutoff
import Paper.Step03

/-! # The normalized autocorrelation in the finite overlap integral

The properties of Paper.Weight only require continuity and centrality, so
the smooth scalar trace extension at 2 is unnecessary for these finite
integrals. The field, plaquettes, fermion links and orientation are those
of Paper.Target and Paper.Partition.
-/
namespace Paper.ConnectedCutoff
open Matrix Complex MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

variable {δ : ℝ}

theorem gram_regular (hδ : 0 < δ) (hs : δ ≤ 1/1000) {N : ℕ+} {β : ℝ}
    (U : GaugeField (N*2)) (hn : wilsonWeight β (haarGram (unitBump δ)) U ≠ 0) :
    Regular (fermionLinks U) := by
  obtain ⟨_,hb,_⟩ := unitBump_cutoff hδ hs
  have hsize (x i j) (h : i < j) : size (plaquette U x i j) ≤ δ := by
    have hne := (Finset.prod_ne_zero_iff.mp hn) (x,i,j) (Finset.mem_univ _)
    rw [if_pos h] at hne
    exact (haarGram_small hb _ (right_ne_zero_of_mul hne)).trans (by linarith)
  have hp (x i j) (h : i ≠ j) : size (plaquette U x i j) ≤ δ := by
    rcases lt_or_gt_of_ne h with hij|hji
    · exact hsize x i j hij
    · rw [plaquette_flip,size_inv]
      exact hsize x j i hji
  intro x i j hij
  have h := loop_size U hp x hij
  have b := adjoint_near (plaquette (fermionLinks U) x i j)
  change _ ≤ 2 * size _ at b
  linarith

/-- A Paper.Weight for the very same positive-type Wilson factor. -/
def gramWeight (N : ℕ+) (β : ℝ) (hδ : 0 < δ) (hs : δ ≤ 1/1000) : Weight N where
  density := wilsonWeight β (haarGram (unitBump δ))
  regular := gram_regular hδ hs
  continuous := by
    have h := haarGram_continuous (unitBump_cutoff hδ hs).1.continuous
    refine continuous_finsetProd _ fun p _ => ?_
    split_ifs
    · have q := plaquette_continuous (M:=N*2) p.1 p.2.1 p.2.2
      exact (Real.continuous_exp.comp (continuous_const.mul
        (continuous_re.comp (Continuous.matrix_trace (continuous_subtype_val.comp q))))).mul
          (h.comp q)
    · exact continuous_const
  nonneg U := Finset.prod_nonneg fun p _ => by
    split_ifs
    · exact mul_nonneg (Real.exp_pos _).le
        (haarGram_nonneg (unitBump_cutoff hδ hs).1.nonneg _)
    · exact zero_le_one
  invariant t U := by
    have h := haarGram_class (unitBump_cutoff hδ hs).1.classFunction
    have ht (g k : SU2) : trace (k*g*k⁻¹).val = trace g.val := by
      change trace (k.val*g.val*(k⁻¹).val) = _
      have q : (k⁻¹).val*k.val = 1 := congrArg Subtype.val (inv_mul_cancel k)
      rw [trace_mul_comm,← mul_assoc,q,one_mul]
    refine Finset.prod_congr rfl fun p _ => ?_
    split_ifs
    · rw [plaquette_gauge,h,ht]
    · rfl
  free := Finset.prod_pos fun p _ => by
    split_ifs
    · rw [plaquette_trivial,(unitBump_cutoff hδ hs).2.2,mul_one]
      exact Real.exp_pos _
    · exact one_pos

/-- The finite signed Berezin integral has a strictly positive vacuum
after division by the fixed orientation constant. All tame marks are
integrable, whether or not the configuration has zero modes. -/
theorem gram_lattice {N : ℕ+} (β : ℝ) (hδ : 0 < δ) (hs : δ ≤ 1/1000) :
    let c := haarGram (unitBump δ)
    0 < latticeIntegral (N:=N) β c (fun _ => 1) / massIntegral N ∧
    latticeIntegral (N:=N) β c (fun _ => 1) ≠ 0 ∧
    ∀ O : GaugeField (N*2) → Grassmann N, Tame O →
      Integrable (fun U => wilsonWeight β c U * berezin
        (gaussian (onSpin chargeConj * overlap (opposite N) (fermionLinks U)) * O U))
        (gaugeMeasure (N*2)) := by
  intro c
  let w := gramWeight N β hδ hs
  have e : latticeIntegral (N:=N) β c (fun _ => 1) =
      functional w (opposite N) 0 0 (fun _ => 1) * massIntegral N := by
    unfold latticeIntegral functional
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    change (w.density U:ℂ)*berezin (gaussian _*1) = (w.density U:ℂ)*1*_*_
    by_cases hd : w.density U = 0
    · simp [hd]
    have k := gluino_berezin (opposite N) (fermionLinks U) (w.regular U hd) 0
    rw [massless] at k
    rw [mul_one,mul_one,mul_assoc]
    exact congrArg _ k
  have hp := (finite_functional (opposite N) w).2.2.2.1
  rw [e,mul_div_assoc,div_self mass_ne,mul_one]
  exact ⟨hp,mul_ne_zero hp.ne' mass_ne,
    fun _ hO => (lattice (opposite N) w).integrable_tame hO⟩

end
end Paper.ConnectedCutoff
