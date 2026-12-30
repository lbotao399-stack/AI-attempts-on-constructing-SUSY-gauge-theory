import Paper.Decay
import Paper.Step02

/-! # Quadratic forms that depend on a gauge field

`Controlled` collects what one step of the flow needs from a quadratic form: a gap, exponential decay of the form and of its
inverse, and a determinant that is the exponential of a sum of local terms. All of it follows from the gap and from the decay of the form. -/
namespace Paper
open Matrix Complex
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {N : ℕ+}

/-- The two gauge fields have the same links at all sites within distance `R` of `x`. -/
def AgreeNear (x : Lattice N) (R : ℕ) (U V : GaugeField N) : Prop := ∀ y i, distance x y ≤ R → U (y,i)=V (y,i)
/-- The matrix `K U` has the gap `c` for every gauge field in `S`. Its entries and those of its inverse decay exponentially.
Its determinant is the exponential of a sum over the sites of bounded terms, and the term of the site `x` depends on the links at distance
`R` from `x` only by an amount that is exponentially small in `R`. -/
structure Controlled {σ : Type} [Fintype σ] [DecidableEq σ] (S : Set (GaugeField N))
    (K : GaugeField N → Matrix (Lattice N × σ) (Lattice N × σ) ℂ) (c C r : ℝ) : Prop where
  gap : ∀ U ∈ S, HasGap c (K U)
  decay : ∀ U ∈ S, ∀ p q, ‖K U p q‖ ≤ C*r^distance p.1 q.1
  propagator : ∀ U ∈ S, IsUnit (K U) ∧ ∀ p q, ‖(K U)⁻¹ p q‖ ≤ C*r^distance p.1 q.1
  determinant : ∃ w : GaugeField N → Lattice N → ℂ, (∀ U ∈ S, det (K U)=Complex.exp (∑ x, w U x)) ∧
    (∀ U ∈ S, ∀ x, ‖w U x‖ ≤ C) ∧ ∀ U ∈ S, ∀ V ∈ S, ∀ x R, AgreeNear x R U V → ‖w U x-w V x‖ ≤ C*r^R

lemma distance_self (x : Lattice N) : distance x x=0 := YM.Lattice.separation_self (n:=N) x
lemma distance_comm (x y : Lattice N) : distance x y=distance y x := YM.Lattice.separation_comm (n:=N) x y
lemma distance_triangle (x y z : Lattice N) : distance x z ≤ distance x y+distance y z := YM.Lattice.separation_triangle (n:=N) x y z
lemma distance_add (x y z : Lattice N) : distance (x+z) (y+z)=distance x y := YM.Lattice.separation_translate (n:=N) x y z
lemma AgreeNear.mono {x y : Lattice N} {R T : ℕ} {U V : GaugeField N} (h : AgreeNear x R U V) (d : distance x y+T ≤ R) : AgreeNear y T U V :=
  fun z i k => h z i ((distance_triangle x y z).trans (by omega))

lemma summable_abs {q : ℝ} (q0 : 0 ≤ q) (q1 : q<1) : Summable fun k : ℤ => q^k.natAbs := by
  refine Summable.of_nat_of_neg ?_ ?_ <;> simpa using summable_geometric_of_lt_one q0 q1
/-- The sum of `q ^ distance` is bounded uniformly in the size of the lattice. -/
lemma lattice_sum {q : ℝ} (q0 : 0 < q) (q1 : q<1) : ∃ S : ℝ, 0<S ∧ ∀ (N : ℕ+) (x : Lattice N), ∑ y, q^distance x y ≤ S := by
  obtain ⟨p,p0,p1,hp⟩ : ∃ p : ℝ, 0<p ∧ p<1 ∧ p^4=q := ⟨q^((4:ℕ):ℝ)⁻¹,by positivity,Real.rpow_lt_one q0.le q1 (by norm_num),
    Real.rpow_inv_natCast_pow q0.le (by norm_num)⟩
  have s := summable_abs p0.le p1
  have s1 : 1 ≤ ∑' k : ℤ, p^k.natAbs := by simpa using s.le_tsum 0 (fun k _ => by positivity)
  refine ⟨(∑' k : ℤ, p^k.natAbs)^4,by positivity,fun N x => ?_⟩
  haveI : NeZero N.val := ⟨N.pos.ne'⟩
  have a : ∀ y : Lattice N, q^distance x y ≤ ∏ i, p^((x i-y i).valMinAbs.natAbs) := fun y => by
    rw [← hp,← pow_mul,Finset.prod_pow_eq_pow_sum]
    refine pow_le_pow_of_le_one p0.le p1.le ?_
    calc ∑ i, (x i-y i).valMinAbs.natAbs ≤ ∑ _ : Fin 4, distance x y := Finset.sum_le_sum fun i _ =>
          Finset.le_sup (f:=fun i => ((x-y) i).valMinAbs.natAbs) (Finset.mem_univ i)
      _ = _ := by simp
  have b : ∀ u : ZMod N.val, ∑ v, p^((u-v).valMinAbs.natAbs) ≤ ∑' k : ℤ, p^k.natAbs := fun u => by
    have j : Function.Injective fun v : ZMod N.val => (u-v).valMinAbs := fun v w h => by
      have := congrArg (Int.cast : ℤ → ZMod N.val) h
      simpa using this
    calc _ = ∑ k ∈ Finset.univ.map ⟨_,j⟩, p^k.natAbs := by rw [Finset.sum_map]; rfl
      _ ≤ _ := s.sum_le_tsum _ fun _ _ => by positivity
  calc _ ≤ ∑ y : Lattice N, ∏ i, p^((x i-y i).valMinAbs.natAbs) := Finset.sum_le_sum fun y _ => a y
    _ = ∏ i, ∑ v, p^((x i-v).valMinAbs.natAbs) := (Fintype.prod_sum fun i v => p^((x i-v).valMinAbs.natAbs)).symm
    _ ≤ ∏ _ : Fin 4, ∑' k : ℤ, p^k.natAbs := Finset.prod_le_prod (fun i _ => by positivity) fun i _ => b _
    _ = _ := by simp

/-- **The gap controls everything.** The constants do not depend on the lattice size, the set of gauge fields or the matrix. -/
theorem controlled_of_gap (σ : Type) [Fintype σ] [DecidableEq σ] [Nonempty σ] {c C ρ : ℝ} (hc : 0<c) (hC : 0<C) (h0 : 0<ρ) (h1 : ρ<1) :
    ∃ C' r : ℝ, 0<C' ∧ 0<r ∧ r<1 ∧ ∀ (N : ℕ+) (S : Set (GaugeField N)) (K : GaugeField N → Matrix (Lattice N × σ) (Lattice N × σ) ℂ),
      (∀ U ∈ S, HasGap c (K U)) → (∀ U ∈ S, ∀ p q, ‖K U p q‖ ≤ C*ρ^distance p.1 q.1) →
      (∀ U ∈ S, ∀ V ∈ S, ∀ p q R, AgreeNear p.1 R U V → ‖K U p q-K V p q‖ ≤ C*ρ^R) → Controlled S K c C' r := by
  have q0 : 0<√ρ := Real.sqrt_pos.mpr h0
  have q1 : √ρ<1 := by rw [Real.sqrt_lt' one_pos]; linarith
  have qs : √ρ^2=ρ := Real.sq_sqrt h0.le
  obtain ⟨S₀,S0,hS⟩ := lattice_sum q0 q1
  have n0 : (0:ℝ)<Fintype.card σ := by exact_mod_cast Fintype.card_pos
  obtain ⟨κ,C₁,r,κ0,C0,r0,r1,H⟩ := gap_decay c C √ρ (Fintype.card σ*S₀) hc hC q0 q1 (by positivity)
  set e := max r ρ with he
  have rm : r ≤ e := le_max_left _ _
  have ρm : ρ ≤ e := le_max_right _ _
  have m0 : 0<e := r0.trans_le rm
  refine ⟨C+C₁+Fintype.card σ*(C₁+‖(Real.log κ⁻¹ : ℂ)‖),e,by positivity,m0,max_lt r1 h1,fun N S K g b l => ?_⟩
  have big : C₁ ≤ C+C₁+Fintype.card σ*(C₁+‖(Real.log κ⁻¹ : ℂ)‖) := by
    have : 0 ≤ Fintype.card σ*(C₁+‖(Real.log κ⁻¹ : ℂ)‖) := by positivity
    linarith
  obtain ⟨A,B⟩ := H (n:=Lattice N × σ) (fun p q => distance p.1 q.1) (fun p => distance_self _) (fun p q r => distance_triangle _ _ _)
    (fun p q => distance_comm _ _) (fun p => by
      rw [Fintype.sum_prod_type]; simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum]
      gcongr; exact hS N p.1)
  simp only [qs] at A B
  refine ⟨g,fun U hU p q => (b U hU p q).trans ?_,fun U hU => ⟨(A _ (g U hU) (b U hU)).1,fun p q => ((A _ (g U hU) (b U hU)).2.1 p q).trans ?_⟩,
    fun U x => ∑ s, (logTerm κ (K U) (x,s)+(Real.log κ⁻¹ : ℂ)),fun U hU => ?_,fun U hU x => ?_,fun U hU V hV x R h => ?_⟩
  · have : 0 ≤ C₁+Fintype.card σ*(C₁+‖(Real.log κ⁻¹ : ℂ)‖) := by positivity
    gcongr; linarith
  · gcongr
  · rw [(A _ (g U hU) (b U hU)).2.2.2,← Fintype.sum_prod_type (f:=fun p => logTerm κ (K U) p+(Real.log κ⁻¹ : ℂ)),Finset.sum_add_distrib,Complex.exp_add,mul_comm]
    congr 1
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Complex.exp_nat_mul,← Complex.ofReal_exp,Real.exp_log (inv_pos.mpr κ0)]; push_cast; rfl
  · refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (C₁+‖(Real.log κ⁻¹ : ℂ)‖) fun s _ => (norm_add_le _ _).trans ?_).trans ?_)
    · gcongr; exact (A _ (g U hU) (b U hU)).2.2.1 _
    · rw [Finset.card_univ,nsmul_eq_mul]; linarith
  · dsimp only
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (C₁*r^R) fun s _ => ?_).trans ?_)
    · rw [add_sub_add_right_eq_sub]
      refine B _ _ (g U hU) (g V hV) (b U hU) (b V hV) (x,s) R fun p q d => l U hU V hV p q _ (h.mono ?_)
      dsimp only at d ⊢; omega
    · rw [Finset.card_univ,nsmul_eq_mul,← mul_assoc]
      have : 0 ≤ Fintype.card σ*‖(Real.log κ⁻¹ : ℂ)‖ := by positivity
      gcongr; rw [mul_add]; linarith
end
end Paper
