import Paper.GaugeCells

/-! # The mass gap of the gauge form -/
set_option linter.unusedSectionVars false
namespace Paper
open Matrix Complex
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {N : ℕ+}

/-- The field is controlled by its curls, the links of the tree, and the averages. -/
lemma mass_bound {b : ℕ} (hb : 0<b) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ+), b ∣ N.val → ∀ (ε : ℝ) (U : GaugeField N) (X : Links N), 0 ≤ ε → Small ε U →
    ell (mass X) ≤ C*(ell (load ε U X)+ell (tree b X)+∑ i, ell fun y => ‖average b U X y i‖) := by
  choose Ci Ci0 HI using fun i => inner_bound hb i
  obtain ⟨Cp,Cp0,HP⟩ := poincare_tree (V:=Two) hb
  set CI := ∑ i, Ci i with hCI
  have CI0 : 0 ≤ CI := Finset.sum_nonneg fun i _ => Ci0 i
  set K : ℝ := 4*b*((b+1)+2*CI)+b^5*CI with hK
  have K0 : 0 ≤ K := by positivity
  refine ⟨8*CI+8*Cp*K+Cp,by positivity,fun N hN ε U X e0 h => ?_⟩
  set e := ell (load ε U X) with he
  set T := ell (tree b X) with hT
  have e1 : 0 ≤ e := ell_nonneg _
  have T1 : 0 ≤ T := ell_nonneg _
  have I : ∀ i, ell (inner b X i) ≤ CI*(2*(e+T)) := fun i => (HI i N hN ε U X e0 h).trans
    (mul_le_mul (Finset.single_le_sum (fun i _ => Ci0 i) (Finset.mem_univ i)) (by linarith) (by positivity) CI0)
  have R : ∀ i j, ell (rung b ε U X i j) ≤ (b+1)*e+2*(CI*(2*(e+T))) := fun i j => by
    refine (ell_add _ _).trans (add_le_add (ell_mul _ (by positivity) _).le ((ell_add _ _).trans ?_))
    rw [ell_shift (inner b X j)]; linarith [I j]
  have P : ∀ i, ell (fun x => ‖last b U X i x‖) ≤ Cp*(2*K*(e+T)+ell fun y => ‖average b U X y i‖) := fun i => by
    refine (HP N hN (fun e => turnHom (U e)) (last b U X i)).trans (mul_le_mul_of_nonneg_left ?_ Cp0)
    have s1 : ell (treeSlopes b (fun e => turnHom (U e)) (last b U X i)) ≤ 4*(b*((b+1)*e+2*(CI*(2*(e+T))))) := by
      refine (ell_mono (fun x => Finset.sum_nonneg fun j _ => by split_ifs <;> positivity) (g:=fun x => ∑ j, ∑ k ∈ Finset.range b, rung b ε U X i j (x+k • unitStep i)) fun x => Finset.sum_le_sum fun j _ => ?_).trans ?_
      · split_ifs with t
        · exact last_step X hb hN e0 h i j x t
        · exact Finset.sum_nonneg fun k _ => rung_nonneg X e0 _ _ _
      · refine (ell_sum _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _ (b*((b+1)*e+2*(CI*(2*(e+T)))):ℝ) fun j _ => ?_).trans (by simp))
        refine (ell_sum _ _).trans ((Finset.sum_le_card_nsmul _ _ ((b+1)*e+2*(CI*(2*(e+T))):ℝ) fun k _ => ?_).trans (by rw [Finset.card_range,nsmul_eq_mul]))
        rw [ell_shift (rung b ε U X i j)]; exact R i j
    have s2 : ell (fun y => ‖cellMean b (fun e => turnHom (U e)) (last b U X i) y‖) ≤ (ell fun y => ‖average b U X y i‖)+b^4*(b*(CI*(2*(e+T)))) := by
      refine (ell_mono (fun x => norm_nonneg _) (last_mean X hb hN i)).trans ((ell_add _ _).trans (add_le_add_right ?_ _))
      refine (ell_sum _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _ (b*(CI*(2*(e+T))):ℝ) fun d _ => ?_).trans (by simp))
      refine (ell_sum _ _).trans ((Finset.sum_le_card_nsmul _ _ (CI*(2*(e+T)):ℝ) fun k _ => ?_).trans (by simp))
      have : ell (fun x => inner b X i (x+cellPoint d+k • unitStep i))=ell (inner b X i) := by
        simp only [add_assoc]; exact ell_shift _ _
      rw [this]; exact I i
    have b0 : (0:ℝ) ≤ b := Nat.cast_nonneg b
    have z1 : 0 ≤ (b:ℝ)*(b+1)*T := by positivity
    have z2 : 0 ≤ (b:ℝ)*(b+1)*e := by positivity
    calc _ ≤ _ := add_le_add s1 s2
      _ ≤ _ := by rw [hK]; nlinarith
  have M : ∀ x, mass X x ≤ ∑ i, (inner b X i x+‖last b U X i x‖) := fun x => Finset.sum_le_sum fun i _ => by
    unfold inner; split_ifs with c
    · exact le_add_of_nonneg_right (norm_nonneg _)
    · have : b-1-offset b x i=0 := by omega
      unfold last; rw [this,turn_norm,zero_smul,add_zero,zero_add]
  calc _ ≤ _ := ell_mono (mass_nonneg X) M
    _ ≤ ∑ i, (CI*(2*(e+T))+Cp*(2*K*(e+T)+ell fun y => ‖average b U X y i‖)) :=
      (ell_sum _ _).trans (Finset.sum_le_sum fun i _ => (ell_add _ _).trans (add_le_add (I i) (P i)))
    _ = 8*CI*(e+T)+8*Cp*K*(e+T)+Cp*∑ i, ell fun y => ‖average b U X y i‖ := by
      simp only [mul_add,Finset.sum_add_distrib,← Finset.mul_sum]; simp; ring
    _ ≤ _ := by
      have q0 : 0 ≤ ∑ i, ell fun y => ‖average b U X y i‖ := Finset.sum_nonneg fun i _ => ell_nonneg _
      generalize (∑ i, ell fun y => ‖average b U X y i‖)=q at q0 ⊢
      have v1 : 0 ≤ (8*CI+8*Cp*K)*q := by positivity
      have v2 : 0 ≤ Cp*(e+T) := by positivity
      linarith
lemma link_sq (A : LinkField N) (e : Lattice N × Fin 4) : ‖linkMatrix A e‖^2=∑ a, A (e.1,e.2,a)^2 := by
  rw [linkMatrix,(generator_pauli _).norm_sq]
  simp [pauliSum,pauli,Fin.sum_univ_three,trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]; ring
lemma average_generator (b : ℕ) (U : GaugeField N) (A : LinkField N) (y i) : Generator (gaugeAverage b U A y i) := by
  unfold gaugeAverage; split_ifs
  · exact (generator_sum _ _ fun d => generator_sum _ _ fun k => (generator_pauli _).turn _).smul _
  · exact generator_zero
lemma sum_sq4 (f : Fin 4 → ℝ) : (∑ i, f i)^2 ≤ 4*∑ i, f i^2 := by
  have := sq_sum_le_card_mul_sum_sq (s:=(Finset.univ : Finset (Fin 4))) (f:=f); simpa using this
/-- The energy is, up to an error proportional to the curvature, the sum of the squares of the curls, the averages and the links of the tree. -/
lemma energy_lower (b : ℕ) {ε : ℝ} (e0 : 0 ≤ ε) {U : GaugeField N} (h : Small ε U) (A : LinkField N) :
    ell (curls U (linkMatrix A))^2+ell (tree b (linkMatrix A))^2+(∑ i, ell fun y => ‖average b U (linkMatrix A) y i‖)^2 ≤
      16*(gaugeEnergy b U A+6400*ε*ell (mass (linkMatrix A))^2) := by
  classical
  set X := linkMatrix A with hX
  set c : Lattice N → ℝ := fun x => ∑ i, ∑ j, if i<j then ‖curl U X x i j‖^2 else 0 with hc
  have a1 : ∀ x, curls U X x^2 ≤ 16*c x := fun x => by
    refine (sum_sq4 _).trans ?_
    have : ∀ i, (∑ j, if i<j then ‖curl U X x i j‖ else 0)^2 ≤ 4*∑ j, if i<j then ‖curl U X x i j‖^2 else 0 := fun i => by
      refine (sum_sq4 _).trans (le_of_eq ?_)
      congr 1; exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    calc _ ≤ 4*∑ i, 4*∑ j, (if i<j then ‖curl U X x i j‖^2 else 0) := by gcongr with i; exact this i
      _ = _ := by rw [← Finset.mul_sum]; simp only [hc]; ring
  have a2 : ∀ x, tree b X x^2 ≤ 4*∑ i, if TreeLink b x i then ∑ a, A (x,i,a)^2 else 0 := fun x => by
    refine (sum_sq4 _).trans (le_of_eq ?_)
    congr 1; exact Finset.sum_congr rfl fun i _ => by
      split_ifs
      · exact link_sq A (x,i)
      · simp
  have a3 : (∑ i, ell fun y => ‖average b U X y i‖)^2 ≤ 4*∑ x, ∑ i, (trace (gaugeAverage b U A x i*gaugeAverage b U A x i)).re/2 := by
    refine (sum_sq4 _).trans (le_of_eq ?_)
    rw [Finset.sum_comm (s:=Finset.univ (α:=Lattice N))]; congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ell_sq]
    exact Finset.sum_congr rfl fun x _ => (average_generator b U A x i).norm_sq
  have p : ∀ x i j, i<j → ‖curl U X x i j‖^2-ε*(16*nearby X x^2) ≤ plaquetteEnergy U A x i j := fun x i j l => by
    have g : ∀ e, Generator (X e) := fun e => generator_pauli _
    have t := bending_bound (P:=(plaquette U x i j).val) (g (x,i)) ((g (x+unitStep i,j)).turn (U (x,i)))
      ((g (x+unitStep j,i)).turn (U (x,i)*U (x+unitStep i,j)*(U (x+unitStep j,i))⁻¹)).neg ((g (x,j)).turn (plaquette U x i j)).neg
    rw [norm_neg,norm_neg,turn_norm,turn_norm,turn_norm,← sub_eq_add_neg,← sub_eq_add_neg] at t
    refine le_trans (sub_le_sub le_rfl (mul_le_mul (h x i j) ?_ (by positivity) e0)) t
    calc _ ≤ (4*nearby X x)^2 := pow_le_pow_left₀ (by positivity) (by linarith [le_nearby X x i,le_nearby' X x j i,le_nearby' X x i j,le_nearby X x j]) 2
      _ = _ := by ring
  have q : ∀ x, c x-ε*(256*nearby X x^2) ≤ ∑ i, ∑ j, if i<j then plaquetteEnergy U A x i j else 0 := fun x => by
    have : c x-∑ i : Fin 4, ∑ j : Fin 4, ε*(16*nearby X x^2) ≤ ∑ i, ∑ j, if i<j then plaquetteEnergy U A x i j else 0 := by
      simp only [hc]
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun j _ => ?_
      split_ifs with l
      · exact p x i j l
      · rw [zero_sub]; exact neg_nonpos.mpr (by positivity)
    refine le_trans (le_of_eq ?_) this
    simp; ring
  have en : gaugeEnergy b U A=(∑ x, ∑ i, ∑ j, if i<j then plaquetteEnergy U A x i j else 0)+
      ((∑ x, ∑ i, (trace (gaugeAverage b U A x i*gaugeAverage b U A x i)).re/2)+∑ x, ∑ i, if TreeLink b x i then ∑ a, A (x,i,a)^2 else 0) := by
    unfold gaugeEnergy; rw [(action_second U A).deriv]; simp only [Finset.sum_add_distrib]
  have sa : ∑ x, nearby X x^2 ≤ 25*ell (mass X)^2 := by
    rw [← ell_sq]
    calc _ ≤ (5*ell (mass X))^2 := pow_le_pow_left₀ (ell_nonneg _) (ell_nearby X) 2
      _ = _ := by ring
  have b1 : ell (curls U X)^2 ≤ 16*∑ x, c x := by rw [ell_sq,Finset.mul_sum]; exact Finset.sum_le_sum fun x _ => a1 x
  have b2 : ell (tree b X)^2 ≤ 4*∑ x, ∑ i, if TreeLink b x i then ∑ a, A (x,i,a)^2 else 0 := by rw [ell_sq,Finset.mul_sum]; exact Finset.sum_le_sum fun x _ => a2 x
  have b3 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => q x
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum] at b3
  have b4 := mul_le_mul_of_nonneg_left sa (by positivity : 0 ≤ ε*256)
  have b5 := (sq_nonneg _).trans b2
  have b6 := (sq_nonneg _).trans a3
  rw [en]; linarith
/-- **The gauge form has a mass gap** when the curvature of the background is small. The gap does not depend on the lattice or the background. -/
theorem gauge_gap {b : ℕ} (hb : 0<b) : ∃ ε c : ℝ, 0<ε ∧ 0<c ∧ ∀ (N : ℕ+), b ∣ N.val → ∀ U : GaugeField N, Small ε U → HasGap c (gaugeForm b U) := by
  obtain ⟨C,C0,H⟩ := mass_bound hb
  set D := 192*C^2+1 with hD
  have D0 : 0<D := by positivity
  set ε := (20*C+12800*D+1)⁻¹ with hε
  have P0 : 0<20*C+12800*D+1 := by positivity
  have ε0 : 0<ε := by positivity
  have ε1 : 20*C*ε+12800*D*ε+ε=1 := by rw [hε]; field_simp
  refine ⟨ε,(2*D)⁻¹,ε0,by positivity,fun N hN U h => ?_⟩
  have real : ∀ A : LinkField N, ∑ p, A p^2 ≤ 2*D*gaugeEnergy b U A := fun A => by
    set X := linkMatrix A with hX
    have m := H N hN ε U X ε0.le h
    have l := energy_lower b ε0.le h A
    rw [← hX] at l
    set M := ell (mass X) with hM
    set z := ell (curls U X) with hz
    set T := ell (tree b X) with hT
    set Q := ∑ i, ell fun y => ‖average b U X y i‖ with hQ
    have M0 : 0 ≤ M := ell_nonneg _
    have z0 : 0 ≤ z := ell_nonneg _
    have T0 : 0 ≤ T := ell_nonneg _
    have Q0 : 0 ≤ Q := Finset.sum_nonneg fun i _ => ell_nonneg _
    have e : ell (load ε U X) ≤ z+10*ε*M := by
      refine (ell_add _ _).trans (add_le_add_right ?_ _)
      rw [ell_mul _ (by positivity)]
      have := mul_le_mul_of_nonneg_left (ell_nearby X) (by positivity : 0 ≤ 2*ε); linarith
    have k1 : M ≤ C*(z+10*ε*M+T+Q) := m.trans (by gcongr)
    have k2 : 20*C*ε*M ≤ M := mul_le_of_le_one_left M0 (by nlinarith [mul_pos D0 ε0])
    have k3 : M ≤ 2*C*(z+T+Q) := by linarith
    have k4 : M^2 ≤ D*(gaugeEnergy b U A+6400*ε*M^2) := by
      have s : (z+T+Q)^2 ≤ 3*(z^2+T^2+Q^2) := by nlinarith [sq_nonneg (z-T),sq_nonneg (z-Q),sq_nonneg (T-Q)]
      have u : 0 ≤ gaugeEnergy b U A+6400*ε*M^2 := by nlinarith [sq_nonneg z,sq_nonneg T,sq_nonneg Q]
      calc M^2 ≤ (2*C*(z+T+Q))^2 := pow_le_pow_left₀ M0 k3 2
        _ = 4*C^2*(z+T+Q)^2 := by ring
        _ ≤ 4*C^2*(3*(16*(gaugeEnergy b U A+6400*ε*M^2))) := by gcongr; exact s.trans (by linarith)
        _ ≤ _ := by rw [hD]; nlinarith
    have k5 : 12800*D*ε*M^2 ≤ M^2 := mul_le_of_le_one_left (sq_nonneg M) (by nlinarith [mul_nonneg C0 ε0.le])
    have k6 : M^2 ≤ 2*D*gaugeEnergy b U A := by linarith
    refine le_trans ?_ k6
    rw [hM,ell_sq,Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Fintype.sum_prod_type]
    calc _ = ∑ i, ‖X (x,i)‖^2 := Finset.sum_congr rfl fun i _ => (link_sq A (x,i)).symm
      _ ≤ _ := Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _
  intro v
  rw [gaugeForm_energy,inv_mul_le_iff₀ (by positivity),mul_add]
  refine le_trans (le_of_eq ?_) (add_le_add (real fun p => (v p).re) (real fun p => (v p).im))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]; ring
end
end Paper
