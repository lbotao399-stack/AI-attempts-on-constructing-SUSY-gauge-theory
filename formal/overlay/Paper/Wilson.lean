import Paper.Average

/-! # The Wilson weight of the target theorem is a weight -/
namespace Paper
open Matrix Complex
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
variable {N : ℕ+}

/-- The distance from the identity. -/
def size (g : SU2) : ℝ := ‖g.val-1‖
section
attribute [local instance] YM.CF.opCStarAlgebra
lemma unitary_su (g : SU2) : g.val ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := (mem_specialUnitaryGroup_iff.mp g.property).1
lemma size_mul (g h : SU2) : size (g*h) ≤ size g+size h := by
  unfold size
  have e : (g*h).val-1=(g.val-1)*h.val+(h.val-1) := by change g.val*h.val-1=_; noncomm_ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [CStarRing.norm_mul_mem_unitary _ (unitary_su h)]
lemma size_conj (g h : SU2) : size (h*g*h⁻¹)=size g := by
  unfold size
  have q : h.val*(h⁻¹).val=1 := congrArg Subtype.val (mul_inv_cancel h)
  have e : (h*g*h⁻¹).val-1=h.val*(g.val-1)*(h⁻¹).val := by
    change h.val*g.val*(h⁻¹).val-1=_
    rw [mul_sub,sub_mul,mul_one,q]
  rw [e,CStarRing.norm_mul_mem_unitary _ (unitary_su h⁻¹),CStarRing.norm_mem_unitary_mul _ (unitary_su h)]
lemma size_inv (g : SU2) : size g⁻¹=size g := by
  unfold size
  have q : g.val*(g⁻¹).val=1 := congrArg Subtype.val (mul_inv_cancel g)
  have e : -(g.val*((g⁻¹).val-1))=g.val-1 := by rw [mul_sub,q,mul_one,neg_sub]
  rw [← e,norm_neg,CStarRing.norm_mem_unitary_mul _ (unitary_su g)]
end
lemma site_twice (x : Lattice N) (i : Fin 4) : fineSite (x+unitStep i)=fineSite x+unitStep i+unitStep i := by
  rw [← node_is,← node_is]; exact YM.CF.Cube.after x i
/-- A plaquette of the fermion links is a product of four conjugated plaquettes of the gauge field. -/
lemma loop_split (U : GaugeField (N*2)) (x : Lattice N) (i j) : ∃ a b c d : SU2,
    plaquette (fermionLinks U) x i j=a*plaquette U (fineSite x+unitStep i) i j*a⁻¹*(b*plaquette U (fineSite x+unitStep i+unitStep j) i j*b⁻¹)*
      (c*plaquette U (fineSite x) i j*c⁻¹)*(d*plaquette U (fineSite x+unitStep j) i j*d⁻¹) := by
  refine ⟨U (fineSite x,i),U (fineSite x,i)*U (fineSite x+unitStep i,j),1,U (fineSite x,j),?_⟩
  have s : ∀ y : Lattice (N*2), y+unitStep j+unitStep i=y+unitStep i+unitStep j := fun y => add_right_comm _ _ _
  have t : fineSite x+unitStep i+unitStep j+unitStep j=fineSite x+unitStep j+unitStep j+unitStep i := by rw [s,s]
  have u : fineSite x+unitStep i+unitStep j+unitStep i=fineSite x+unitStep i+unitStep i+unitStep j := by rw [s]
  simp only [plaquette,fermionLinks,site_twice,u,t,s (fineSite x)]
  group
lemma loop_size (U : GaugeField (N*2)) {e : ℝ} (h : ∀ x i j, i ≠ j → size (plaquette U x i j) ≤ e) (x : Lattice N) {i j} (ij : i ≠ j) :
    size (plaquette (fermionLinks U) x i j) ≤ 4*e := by
  obtain ⟨a,b,c,d,q⟩ := loop_split U x i j
  rw [q]
  have m1 := size_mul (a*plaquette U (fineSite x+unitStep i) i j*a⁻¹*(b*plaquette U (fineSite x+unitStep i+unitStep j) i j*b⁻¹)*
      (c*plaquette U (fineSite x) i j*c⁻¹)) (d*plaquette U (fineSite x+unitStep j) i j*d⁻¹)
  have m2 := size_mul (a*plaquette U (fineSite x+unitStep i) i j*a⁻¹*(b*plaquette U (fineSite x+unitStep i+unitStep j) i j*b⁻¹)) (c*plaquette U (fineSite x) i j*c⁻¹)
  have m3 := size_mul (a*plaquette U (fineSite x+unitStep i) i j*a⁻¹) (b*plaquette U (fineSite x+unitStep i+unitStep j) i j*b⁻¹)
  simp only [size_conj] at m1 m2 m3
  linarith [h (fineSite x) i j ij,h (fineSite x+unitStep i) i j ij,h (fineSite x+unitStep j) i j ij,h (fineSite x+unitStep i+unitStep j) i j ij]
lemma plaquette_flip {M : ℕ+} (U : GaugeField M) (x : Lattice M) (i j) : plaquette U x j i=(plaquette U x i j)⁻¹ := by simp [plaquette]
lemma plaquette_trivial {M : ℕ+} (x : Lattice M) (i j) : plaquette (trivialField M) x i j=1 := by simp [plaquette,trivialField]
lemma plaquette_continuous {M : ℕ+} (x : Lattice M) (i j) : Continuous fun U : GaugeField M => plaquette U x i j := by unfold plaquette; fun_prop
lemma IsCutoff.continuous {c : SU2 → ℝ} (h : IsCutoff c) : Continuous c := by
  obtain ⟨k,s,e⟩ := h.smooth
  rw [funext e]
  exact s.continuous.comp (continuous_re.comp (Continuous.matrix_trace continuous_subtype_val))
lemma IsCutoff.classFunction {c : SU2 → ℝ} (h : IsCutoff c) (g k : SU2) : c (k*g*k⁻¹)=c g := by
  obtain ⟨f,_,e⟩ := h.smooth
  have t : trace (k*g*k⁻¹).val=trace g.val := by
    change trace (k.val*g.val*(k⁻¹).val)=_
    have q : (k⁻¹).val*k.val=1 := congrArg Subtype.val (inv_mul_cancel k)
    rw [trace_mul_comm,← mul_assoc,q,one_mul]
  rw [e,e,t]
lemma wilson_small {β : ℝ} {c : SU2 → ℝ} (h : IsCutoff c) {M : ℕ+} {U : GaugeField M} (n : wilsonWeight β c U ≠ 0) (x i j) (ij : i ≠ j) :
    size (plaquette U x i j) ≤ 1/1000 := by
  have k : ∀ a b : Fin 4, a<b → size (plaquette U x a b) ≤ 1/1000 := fun a b ab => by
    have := (Finset.prod_ne_zero_iff.mp n) (x,a,b) (Finset.mem_univ _)
    rw [if_pos ab] at this
    exact h.small _ (right_ne_zero_of_mul this)
  rcases lt_or_gt_of_ne ij with q | q
  · exact k i j q
  · rw [plaquette_flip,size_inv]; exact k j i q
/-- The sign convention of the gluino in the target theorem. -/
def opposite (N : ℕ+) : Lattice N := fun _ => ((N.val/2 : ℕ) : ZMod N.val)
/-- The Wilson weight with a cutoff satisfies the conditions of `Weight`. -/
def wilsonFamily (N : ℕ+) (β : ℝ) {c : SU2 → ℝ} (h : IsCutoff c) : Weight N where
  density := wilsonWeight β c
  continuous := by
    refine continuous_finsetProd _ fun p _ => ?_
    split_ifs
    · have q := plaquette_continuous (M:=N*2) p.1 p.2.1 p.2.2
      refine (Real.continuous_exp.comp (continuous_const.mul ?_)).mul (h.continuous.comp q)
      exact continuous_re.comp (Continuous.matrix_trace (continuous_subtype_val.comp q))
    · exact continuous_const
  nonneg U := Finset.prod_nonneg fun p _ => by
    split_ifs
    · exact mul_nonneg (Real.exp_pos _).le (h.nonneg _)
    · exact zero_le_one
  regular U n x i j ij := by
    have a := loop_size U (wilson_small h n) x ij
    have b := adjoint_near (plaquette (fermionLinks U) x i j)
    change _ ≤ 2*size _ at b
    linarith
  invariant t U := by
    refine Finset.prod_congr rfl fun p _ => ?_
    split_ifs
    · rw [plaquette_gauge,h.classFunction]
      have e : trace (t p.1*plaquette U p.1 p.2.1 p.2.2*(t p.1)⁻¹).val=trace (plaquette U p.1 p.2.1 p.2.2).val := by
        change trace ((t p.1).val*(plaquette U p.1 p.2.1 p.2.2).val*((t p.1)⁻¹).val)=_
        have q : ((t p.1)⁻¹).val*(t p.1).val=1 := congrArg Subtype.val (inv_mul_cancel (t p.1))
        rw [trace_mul_comm,← mul_assoc,q,one_mul]
      rw [e]
    · rfl
  free := Finset.prod_pos fun p _ => by
    split_ifs
    · rw [plaquette_trivial]; exact mul_pos (Real.exp_pos _) h.one
    · exact one_pos
end
end Paper
