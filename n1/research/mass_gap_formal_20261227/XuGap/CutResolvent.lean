import XuGap.RegularCuts

/-!
# Uniform estimates for the cutoff inverse, Xu D.2

Use the commutator at order m+2 to control the remainder at order m.
-/
noncomputable section
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {N T : Module.End ℂ D}

theorem RegularCuts.truncation (p : RegularCuts N) (a : TimeRegular N T) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (x : D),
      (1+(j:ℝ)) * ep N m (T x - p.sandwich j T x) ≤ C * ep N (m+2) x := by
  obtain ⟨A,ha,ea⟩ := a.first (m+1) p.increasing
  obtain ⟨B,hb,eb⟩ := a.first m p.increasing
  refine ⟨A+B,add_nonneg ha hb,fun j x => ?_⟩
  have he : T x - p.sandwich j T x =
      (T x - p.inside j (T x)) + p.inside j (T (x - p.inside j x)) := by
    rw [map_sub, map_sub]
    change T x - p.inside j (T (p.inside j x)) = _
    abel
  rw [he,add_mul A B,ep,map_add]
  refine (mul_le_mul_of_nonneg_left (norm_add_le ((N^m) (T x - p.inside j (T x)))
    ((N^m) (p.inside j (T (x - p.inside j x))))) (by positivity : 0 ≤ 1+(j:ℝ))).trans ?_
  rw [mul_add]
  refine add_le_add ((p.tail_ep j m (T x)).trans (ea x)) ?_
  have hb' := (p.norm_ep j m (T (x - p.inside j x))).trans (eb _)
  refine (mul_le_mul_of_nonneg_left hb' (by positivity : 0 ≤ 1+(j:ℝ))).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (p.tail_ep j (m+1) x) hb

theorem RegularCuts.commutator (p : RegularCuts N) (a : TimeRegular N T) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (x : D),
      ‖(N^m) (p.sandwich j T x) - p.sandwich j T ((N^m) x)‖ ≤ C * ep N m x := by
  obtain ⟨C,hc,ec⟩ := a.error m p.increasing
  refine ⟨C,hc,fun j x => ?_⟩
  have hs : ∀ v, (N^m) (p.inside j v) = p.inside j ((N^m) v) := by
    intro v
    rw [← Module.End.mul_apply,((p.swap j).pow_left m).eq,Module.End.mul_apply]
  simp only [RegularCuts.sandwich,Module.End.mul_apply,hs,← map_sub]
  have he := ec (p.inside j x)
  rw [hs x] at he
  exact (p.norm j _).trans (he.trans (mul_le_mul_of_nonneg_left (p.norm_ep j m x) hc))

theorem shifted_commutator (N B : Module.End ℂ D) (hb : B.IsSymmetric)
    (t : ℝ) (m : ℕ) (x : D) :
    ep N m x ≤ ep N m (shifted B t x) + |t| * ‖(N^m) (B x) - B ((N^m) x)‖ := by
  let z := (t : ℂ) * Complex.I
  have hz : ‖z‖ = |t| := by simp [z]
  have he : shifted B t ((N^m) x) =
      (N^m) (shifted B t x) - z • ((N^m) (B x) - B ((N^m) x)) := by
    rw [shifted_apply,shifted_apply,map_add,map_smul,smul_sub]
    unfold z
    abel
  have hi := shifted_lower hb t ((N^m) x)
  rw [he] at hi
  refine hi.trans ((norm_sub_le _ _).trans ?_)
  rw [norm_smul,hz]
  exact le_rfl

theorem RegularCuts.small_inverse (p : RegularCuts N) (a : TimeRegular N T)
    (ht : T.IsSymmetric) (m : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| ≤ δ → ∀ (j : ℕ) (x : D),
      ep N m x ≤ 2 * ep N m (shifted (p.sandwich j T) t x) := by
  obtain ⟨C,hc,ec⟩ := p.commutator a m
  refine ⟨1/(2*(1+C)),by positivity,fun t hs j x => ?_⟩
  have he := shifted_commutator N _ (p.symmetric ht j) t m x
  have hu := mul_le_mul_of_nonneg_left (ec j x) (abs_nonneg t)
  have hv : |t| * C ≤ 1/2 := by
    rw [le_div_iff₀ (by positivity : 0 < 2*(1+C))] at hs
    nlinarith [abs_nonneg t]
  have hw := mul_le_mul_of_nonneg_right hv (show 0 ≤ ep N m x from norm_nonneg _)
  linarith only [he,hu,hw]

theorem shift_difference (N A B : Module.End ℂ D) (t : ℝ) (m : ℕ) (x : D) :
    ep N m (shifted A t x - shifted B t x) = |t| * ep N m (A x - B x) := by
  rw [shifted_apply,shifted_apply,add_sub_add_left_eq_sub,← smul_sub,ep,map_smul,norm_smul]
  simp [ep]

#print axioms XuGap.RegularCuts.truncation
#print axioms XuGap.RegularCuts.commutator
#print axioms XuGap.shifted_commutator
#print axioms XuGap.RegularCuts.small_inverse
#print axioms XuGap.shift_difference

end XuGap
