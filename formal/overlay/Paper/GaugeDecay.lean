import Paper.GaugeEnergy

/-! # Decay and locality of the gauge form -/
set_option linter.unusedSectionVars false
namespace Paper
open Matrix Complex
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {N : ℕ+}

lemma distance_unit (x : Lattice N) (i : Fin 4) : distance x (x+unitStep i) ≤ 1 := by
  refine distance_le fun j => ⟨if j=i then 1 else 0,by split_ifs <;> omega,Or.inr ?_⟩
  change x j+(unitStep i : Lattice N) j=_
  by_cases h : j=i <;> simp [unitStep,h]
lemma distance_cell {b : ℕ} (y : Lattice N) (d : Fin 4 → Fin b) (k : ℕ) (hk : k ≤ b) (i : Fin 4) : distance y (y+cellPoint d+k • unitStep i) ≤ 2*b := by
  refine distance_le fun j => ⟨(d j).val+if j=i then k else 0,by have := (d j).isLt; split_ifs <;> omega,Or.inr ?_⟩
  change y j+((d j).val : ZMod N.val)+(k • (unitStep i : Lattice N)) j=_
  rw [smul_step]; split_ifs <;> push_cast <;> ring
section
variable {b : ℕ} (hb : 0<b) (x : Lattice N)
/-- The energy of a site depends only on the field near it. -/
lemma siteEnergy_field (U : GaugeField N) {A A' : LinkField N} (h : ∀ y i a, distance x y ≤ 2*b+1 → A (y,i,a)=A' (y,i,a)) :
    siteEnergy b U A x=siteEnergy b U A' x := by
  have l : ∀ y i, distance x y ≤ 2*b+1 → linkMatrix A (y,i)=linkMatrix A' (y,i) := fun y i k => by
    unfold linkMatrix; congr 1; funext a; exact h y i a k
  have l0 : ∀ i, linkMatrix A (x,i)=linkMatrix A' (x,i) := fun i => l x i (by rw [distance_self]; omega)
  have l1 : ∀ i j, linkMatrix A (x+unitStep i,j)=linkMatrix A' (x+unitStep i,j) := fun i j => l _ j ((distance_unit x i).trans (by omega))
  have a : ∀ i, gaugeAverage b U A x i=gaugeAverage b U A' x i := fun i => by
    unfold gaugeAverage
    congr 2
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun k hk => ?_
    rw [l _ i ((distance_cell x d k (Finset.mem_range.mp hk).le i).trans (by omega))]
  unfold siteEnergy plaquetteEnergy sides
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [a i]
  have t : ∀ c, A (x,i,c)=A' (x,i,c) := fun c => h x i c (by rw [distance_self]; omega)
  simp only [l0,l1,t]
include hb in
/-- The energy of a site depends only on the links near it. -/
lemma siteAverage_links {U V : GaugeField N} (A : LinkField N) (h : AgreeNear x (3*b+1) U V) (i : Fin 4) : gaugeAverage b U A x i=gaugeAverage b V A x i := by
  have c : ∀ (d : Fin 4 → Fin b) k, k ≤ b → turn (frame b U (x+cellPoint d)*line U (x+cellPoint d) i k)=turn (frame b V (x+cellPoint d)*line V (x+cellPoint d) i k) := fun d k hk => by
    have f : frame b U (x+cellPoint d)=frame b V (x+cellPoint d) := frame_congr hb _ fun y i e => h y i ((distance_triangle x (x+cellPoint d) y).trans (by
      have := distance_cell x d 0 (Nat.zero_le _) i; rw [zero_smul,add_zero] at this; omega))
    have g : line U (x+cellPoint d) i k=line V (x+cellPoint d) i k := line_congr _ i k fun l hl => h _ i ((distance_cell x d l (by omega) i).trans (by omega))
    rw [f,g]
  unfold gaugeAverage
  by_cases e : ∀ j, offset b x j=0
  · rw [if_pos e,if_pos e]
    refine congrArg _ (Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun k hk => ?_)
    exact congrFun (c d k (Finset.mem_range.mp hk).le) _
  · rw [if_neg e,if_neg e]
include hb in
/-- The energy of a site depends only on the links near it. -/
lemma siteEnergy_links {U V : GaugeField N} (A : LinkField N) (h : AgreeNear x (3*b+1) U V) : siteEnergy b U A x=siteEnergy b V A x := by
  have l0 : ∀ i, U (x,i)=V (x,i) := fun i => h x i (by rw [distance_self]; omega)
  have l1 : ∀ i j, U (x+unitStep i,j)=V (x+unitStep i,j) := fun i j => h _ j ((distance_unit x i).trans (by omega))
  have a := siteAverage_links hb x A h
  unfold siteEnergy plaquetteEnergy sides plaquette
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [a i]
  simp only [l0,l1]
lemma siteEnergy_zero (U : GaugeField N) : siteEnergy b U 0 x=0 := by
  have l : ∀ e, linkMatrix (0 : LinkField N) e=0 := fun e => by simp [linkMatrix,pauliSum]
  have t : ∀ g : SU2, turn g 0=0 := fun g => by simp [turn]
  unfold siteEnergy plaquetteEnergy sides gaugeAverage bending
  simp [l,t]
include hb in
/-- The energy of a site is bounded for bounded fields. -/
lemma siteEnergy_bound (U : GaugeField N) {A : LinkField N} (h : ∀ p, |A p| ≤ 2) : |siteEnergy b U A x| ≤ 4*(4*24^2+((6*b)^2+12)) := by
  have p : ∀ a, ‖pauli a‖ ≤ 1 := fun a => by
    have := CStarRing.norm_star_mul_self (x:=pauli a)
    have q : star (pauli a)*pauli a=1 := by
      ext i j; fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [pauli,Matrix.mul_apply,Fin.sum_univ_two]
    rw [q,norm_one] at this; nlinarith [norm_nonneg (pauli a)]
  have l : ∀ e, ‖linkMatrix A e‖ ≤ 6 := fun e => by
    have t : ∀ a, ‖(A (e.1,e.2,a) : ℂ) • pauli a‖ ≤ 2 := fun a => by
      rw [norm_smul,Complex.norm_real]
      exact (mul_le_mul (h _) (p a) (norm_nonneg _) (by norm_num)).trans (by norm_num)
    unfold linkMatrix pauliSum
    rw [Fin.sum_univ_three]
    linarith [norm_add₃_le (a:=(A (e.1,e.2,0) : ℂ) • pauli 0) (b:=(A (e.1,e.2,1) : ℂ) • pauli 1) (c:=(A (e.1,e.2,2) : ℂ) • pauli 2),t 0,t 1,t 2]
  have s : ∀ i j k, ‖sides U A x i j k‖ ≤ 6 := fun i j k => by
    fin_cases k
    · exact l _
    · exact (turn_norm _ _).trans_le (l _)
    · exact (norm_neg _).trans_le ((turn_norm _ _).trans_le (l _))
    · exact (norm_neg _).trans_le ((turn_norm _ _).trans_le (l _))
  have e : ∀ i j, |plaquetteEnergy U A x i j| ≤ 24^2 := fun i j => by
    unfold plaquetteEnergy
    set Y₁ := sides U A x i j 0; set Y₂ := sides U A x i j 1; set Y₃ := sides U A x i j 2; set Y₄ := sides U A x i j 3
    have h1 : ‖Y₁‖ ≤ 6 := s i j 0; have h2 : ‖Y₂‖ ≤ 6 := s i j 1; have h3 : ‖Y₃‖ ≤ 6 := s i j 2; have h4 : ‖Y₄‖ ≤ 6 := s i j 3
    have m : ∀ X Y : Two, ‖X‖ ≤ 6 → ‖Y‖ ≤ 6 → ‖X*Y‖ ≤ 36 := fun X Y a b => (norm_mul_le _ _).trans ((mul_le_mul a b (norm_nonneg _) (by norm_num)).trans (by norm_num))
    unfold bending
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ (by norm_num)]
    refine (trace_two _).trans ?_
    rw [mul_comm]; gcongr
    refine (norm_mul_le _ _).trans ?_
    rw [su_norm,mul_one,two_nsmul]
    have s4 : ‖Y₁*Y₁+Y₂*Y₂+Y₃*Y₃+Y₄*Y₄‖ ≤ ‖Y₁*Y₁‖+‖Y₂*Y₂‖+‖Y₃*Y₃‖+‖Y₄*Y₄‖ := norm_add₄_le
    have s6 : ‖Y₁*Y₂+Y₁*Y₃+Y₁*Y₄+Y₂*Y₃+Y₂*Y₄+Y₃*Y₄‖ ≤ ‖Y₁*Y₂‖+‖Y₁*Y₃‖+‖Y₁*Y₄‖+‖Y₂*Y₃‖+‖Y₂*Y₄‖+‖Y₃*Y₄‖ :=
      (norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans (add_le_add_left norm_add₄_le _)) _)
    have t1 := norm_add_le (Y₁*Y₁+Y₂*Y₂+Y₃*Y₃+Y₄*Y₄) (Y₁*Y₂+Y₁*Y₃+Y₁*Y₄+Y₂*Y₃+Y₂*Y₄+Y₃*Y₄+(Y₁*Y₂+Y₁*Y₃+Y₁*Y₄+Y₂*Y₃+Y₂*Y₄+Y₃*Y₄))
    have t2 := norm_add_le (Y₁*Y₂+Y₁*Y₃+Y₁*Y₄+Y₂*Y₃+Y₂*Y₄+Y₃*Y₄) (Y₁*Y₂+Y₁*Y₃+Y₁*Y₄+Y₂*Y₃+Y₂*Y₄+Y₃*Y₄)
    linarith [m _ _ h1 h1,m _ _ h2 h2,m _ _ h3 h3,m _ _ h4 h4,m _ _ h1 h2,m _ _ h1 h3,m _ _ h1 h4,m _ _ h2 h3,m _ _ h2 h4,m _ _ h3 h4]
  have b0 : (0:ℝ)<b := by exact_mod_cast hb
  have g : ∀ i, ‖gaugeAverage b U A x i‖ ≤ 6*b := fun i => by
    unfold gaugeAverage; split_ifs
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_le_iff₀ (by positivity)]
      have e : ∀ d : Fin 4 → Fin b, ‖∑ k ∈ Finset.range b, turn (frame b U (x+cellPoint d)*line U (x+cellPoint d) i k) (linkMatrix A (x+cellPoint d+k • unitStep i,i))‖ ≤ 6*b := fun d => by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (6:ℝ) fun k _ => (turn_norm _ _).trans_le (l _)).trans ?_)
        simp; linarith
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _ (6*b:ℝ) fun d _ => e d).trans ?_)
      simp
    · rw [norm_zero]; positivity
  unfold siteEnergy
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _ (4*24^2+((6*b)^2+12):ℝ) fun i _ => ?_).trans (by simp; linarith))
  refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_add_le _ _).trans (add_le_add ?_ ?_)))
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _ (24^2:ℝ) fun j _ => ?_).trans (by simp))
    split_ifs
    · exact e i j
    · norm_num
  · rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ (by norm_num)]
    refine (trace_two _).trans ?_
    rw [mul_comm]; gcongr
    refine (norm_mul_le _ _).trans ?_
    rw [_root_.sq]; exact mul_le_mul (g i) (g i) (norm_nonneg _) (by positivity)
  · split_ifs
    · rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
      refine (Finset.sum_le_card_nsmul Finset.univ _ (4:ℝ) fun a _ => ?_).trans (by simp; norm_num)
      rw [← sq_abs]; nlinarith [h (x,i,a),abs_nonneg (A (x,i,a))]
    · norm_num
end
/-- The number of sites in a ball does not depend on the lattice. -/
lemma ball_card (L : ℕ) : ∃ M : ℝ, 0<M ∧ ∀ (N : ℕ+) (x : Lattice N), ∑ y, (if distance x y ≤ L then (1:ℝ) else 0) ≤ M := by
  obtain ⟨S,S0,h⟩ := lattice_sum (q:=1/2) (by norm_num) (by norm_num)
  refine ⟨2^L*S,by positivity,fun N x => ?_⟩
  refine (Finset.sum_le_sum fun y _ => ?_).trans ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left (h N x) (by positivity)))
  split_ifs with k
  · calc (1:ℝ)=2^L*(1/2)^L := by rw [← mul_pow]; norm_num
      _ ≤ _ := by gcongr 2^L*?_; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) k
  · positivity
/-- Decay and locality of the gauge form. -/
lemma gauge_decay {b : ℕ} (hb : 0<b) : ∃ C : ℝ, 0<C ∧ ∀ N : ℕ+,
    (∀ (U : GaugeField N) p q, ‖gaugeForm b U p q‖ ≤ C*(1/2)^distance p.1 q.1) ∧
    ∀ (U V : GaugeField N) p q R, AgreeNear p.1 R U V → ‖gaugeForm b U p q-gaugeForm b V p q‖ ≤ C*(1/2)^R := by
  obtain ⟨M,M0,hM⟩ := ball_card (2*b+1)
  obtain ⟨B,B0,hB⟩ : ∃ B : ℝ, 0<B ∧ ∀ (N : ℕ+) (x : Lattice N) (U : GaugeField N) (A : LinkField N), (∀ p, |A p| ≤ 2) → |siteEnergy b U A x| ≤ B :=
    ⟨_,by positivity,fun N x U A h => siteEnergy_bound hb x U h⟩
  set D := fun (N : ℕ+) (U : GaugeField N) p q x => (siteEnergy b U (Pi.single p 1+Pi.single q 1) x-siteEnergy b U (Pi.single p 1) x-siteEnergy b U (Pi.single q 1) x)/2 with hD
  have s : ∀ (N : ℕ+) (U : GaugeField N) p q, gaugeForm b U p q=((∑ x, D N U p q x : ℝ) : ℂ) := fun N U p q => by
    simp only [gaugeForm,of_apply,energy_sites,hD]
    rw [← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_sub_distrib]
  have one : ∀ (N : ℕ+) (p r : Lattice N × Fin 4 × Fin 3), |(Pi.single p 1 : LinkField N) r| ≤ 1 := fun N p r => by
    by_cases h : r=p
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  have d1 : ∀ (N : ℕ+) (U : GaugeField N) p q x, |D N U p q x| ≤ 2*B := fun N U p q x => by
    have a := hB N x U (A:=Pi.single p 1+Pi.single q 1) fun r => (abs_add_le _ _).trans (by linarith [one N p r,one N q r])
    have a1 := hB N x U (A:=Pi.single p 1) fun r => (one N p r).trans (by norm_num)
    have a2 := hB N x U (A:=Pi.single q 1) fun r => (one N q r).trans (by norm_num)
    rw [abs_le] at a a1 a2 ⊢
    simp only [hD]; constructor <;> linarith [a.1,a.2,a1.1,a1.2,a2.1,a2.2]
  have z1 : ∀ (N : ℕ+) (p : Lattice N × Fin 4 × Fin 3) x, 2*b+1<distance p.1 x → ∀ y i a, distance x y ≤ 2*b+1 → (Pi.single p 1 : LinkField N) (y,i,a)=0 := fun N p x h y i a k => by
    refine Pi.single_eq_of_ne ?_ _
    rintro rfl; rw [distance_comm] at h; exact absurd k (not_le.mpr h)
  have d2 : ∀ (N : ℕ+) (U : GaugeField N) p q x, 2*b+1<distance p.1 x → D N U p q x=0 := fun N U p q x h => by
    have a := siteEnergy_field (b:=b) x U (A:=Pi.single p 1+Pi.single q 1) (A':=Pi.single q 1) fun y i a k => by rw [Pi.add_apply,z1 N p x h y i a k,zero_add]
    have a' := siteEnergy_field (b:=b) x U (A:=Pi.single p 1) (A':=0) fun y i a k => z1 N p x h y i a k
    simp only [hD]; rw [a,a',siteEnergy_zero]; ring
  have d3 : ∀ (N : ℕ+) (U : GaugeField N) p q x, 2*b+1<distance q.1 x → D N U p q x=0 := fun N U p q x h => by
    have a := siteEnergy_field (b:=b) x U (A:=Pi.single p 1+Pi.single q 1) (A':=Pi.single p 1) fun y i a k => by rw [Pi.add_apply,z1 N q x h y i a k,add_zero]
    have a' := siteEnergy_field (b:=b) x U (A:=Pi.single q 1) (A':=0) fun y i a k => z1 N q x h y i a k
    simp only [hD]; rw [a,a',siteEnergy_zero]; ring
  have b1 : ∀ (N : ℕ+) (U : GaugeField N) p q, ‖gaugeForm b U p q‖ ≤ 2*B*M := fun N U p q => by
    rw [s,Complex.norm_real,Real.norm_eq_abs]
    calc _ ≤ ∑ x, 2*B*(if distance p.1 x ≤ 2*b+1 then (1:ℝ) else 0) := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => by
          split_ifs with h
          · rw [mul_one]; exact d1 N U p q x
          · rw [d2 N U p q x (not_le.mp h)]; simp)
      _ ≤ _ := by rw [← Finset.mul_sum]; gcongr; exact hM N p.1
  refine ⟨2*(2*B*M)*((1/2:ℝ)⁻¹)^(5*b+2),by positivity,fun N => ?_⟩
  have f1 : ∀ (U : GaugeField N) p q, 5*b+2<distance p.1 q.1 → gaugeForm b U p q=0 := fun U p q h => by
      rw [s]
      have : ∑ x, D N U p q x=0 := Finset.sum_eq_zero fun x _ => by
        by_cases k : distance p.1 x ≤ 2*b+1
        · refine d3 N U p q x ?_
          have := distance_triangle p.1 x q.1; rw [distance_comm x q.1] at this; omega
        · exact d2 N U p q x (not_le.mp k)
      rw [this]; simp
  have f2 : ∀ (U V : GaugeField N) p q, AgreeNear p.1 (5*b+2) U V → gaugeForm b U p q=gaugeForm b V p q := fun U V p q h => by
      rw [s N U p q,s N V p q]
      refine congrArg Complex.ofReal (Finset.sum_congr rfl fun x _ => ?_)
      by_cases k : distance p.1 x ≤ 2*b+1
      · have e := fun A => siteEnergy_links hb x A (h.mono (T:=3*b+1) (by omega))
        simp only [hD,e]
      · rw [d2 N U p q x (not_le.mp k),d2 N V p q x (not_le.mp k)]
  have F := finite_range (N:=N) (σ:=Fin 4 × Fin 3) (S:=Set.univ) (K:=gaugeForm b) (B:=2*B*M) (ρ:=1/2) (by positivity) (by norm_num) (by norm_num) (5*b+2)
    (fun U _ => b1 N U) (fun U _ => f1 U) (fun U _ V _ => f2 U V)
  exact ⟨fun U => F.1 U trivial,fun U V => F.2 U trivial V trivial⟩
end
end Paper
