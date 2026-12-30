import Paper.GaugeAlgebra

/-! # The energy of a small change of the gauge field -/
set_option linter.unusedSectionVars false
namespace Paper
open Matrix Complex
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {N : ℕ+}

/-! ## The second derivative of the Wilson action -/
lemma pauliSum_smul (t : ℝ) (v : Fin 3 → ℝ) : pauliSum (fun a => t*v a)=t • pauliSum v := by
  unfold pauliSum; rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.ofReal_mul,mul_smul,Complex.coe_smul]
lemma expSU_flow (t : ℝ) (v : Fin 3 → ℝ) : (expSU fun a => t*v a).val=flow (pauliSum v) t := by
  change NormedSpace.exp (I • pauliSum _)=NormedSpace.exp _
  rw [pauliSum_smul,smul_comm]
lemma flow_neg (Y : Two) (t : ℝ) : flow Y t*flow (-Y) t=1 := by
  unfold flow
  rw [smul_neg,smul_neg,← Matrix.exp_add_of_commute (t • (I • Y)) (-(t • (I • Y))) (Commute.refl (t • (I • Y))).neg_right,add_neg_cancel,NormedSpace.exp_zero]
lemma expSU_inv (t : ℝ) (v : Fin 3 → ℝ) : ((expSU fun a => t*v a)⁻¹).val=flow (-pauliSum v) t := by
  have a : (expSU fun a => t*v a).val*((expSU fun a => t*v a)⁻¹).val=1 := congrArg Subtype.val (mul_inv_cancel (expSU fun a => t*v a))
  have b := flow_neg (pauliSum v) t
  rw [expSU_flow] at a
  have c := mul_eq_one_comm.mp a
  calc _ = ((expSU fun a => t*v a)⁻¹).val*(flow (pauliSum v) t*flow (-pauliSum v) t) := by rw [b,mul_one]
    _ = _ := by rw [← mul_assoc,c,one_mul]
lemma turn_flow (g : SU2) (Y : Two) (t : ℝ) : flow (turn g Y) t=g.val*flow Y t*star g.val := by
  have u : IsUnit g.val := ⟨⟨g.val,star g.val,su_right g,su_left g⟩,rfl⟩
  have i : g.val⁻¹=star g.val := Matrix.inv_eq_left_inv (su_left g)
  have := Matrix.exp_conj g.val (t • (I • Y)) u
  rw [i] at this
  rw [flow,flow,← this]; congr 1
  simp only [turn,mul_smul_comm,smul_mul_assoc]
/-- The four changes of the links around a plaquette, transported to its first corner. -/
def sides (U : GaugeField N) (A : LinkField N) (x : Lattice N) (i j : Fin 4) : Fin 4 → Two :=
  ![linkMatrix A (x,i),turn (U (x,i)) (linkMatrix A (x+unitStep i,j)),
    -turn (U (x,i)*U (x+unitStep i,j)*(U (x+unitStep j,i))⁻¹) (linkMatrix A (x+unitStep j,i)),-turn (plaquette U x i j) (linkMatrix A (x,j))]
/-- The second derivative of the action of one plaquette. -/
def plaquetteEnergy (U : GaugeField N) (A : LinkField N) (x : Lattice N) (i j : Fin 4) : ℝ :=
  bending (sides U A x i j 0) (sides U A x i j 1) (sides U A x i j 2) (sides U A x i j 3) (plaquette U x i j).val
lemma turn_neg (g : SU2) (Y : Two) : turn g (-Y)=-turn g Y := by simp [turn]
lemma bend_plaquette (U : GaugeField N) (A : LinkField N) (x : Lattice N) (i j : Fin 4) (t : ℝ) : (plaquette (bend A t U) x i j).val=
    flow (sides U A x i j 0) t*flow (sides U A x i j 1) t*flow (sides U A x i j 2) t*flow (sides U A x i j 3) t*(plaquette U x i j).val := by
  set E := fun e : Lattice N × Fin 4 => expSU (fun a => t*A (e.1,e.2,a)) with hE
  have f : ∀ e, (E e).val=flow (linkMatrix A e) t := fun e => expSU_flow t _
  have f' : ∀ e, ((E e)⁻¹).val=flow (-linkMatrix A e) t := fun e => expSU_inv t _
  have c : ∀ (g : SU2) (Y : Two) (h : SU2), h.val=flow Y t → (g*h*g⁻¹).val=flow (turn g Y) t := fun g Y h e => by rw [turn_flow,← e]; rfl
  have q : plaquette (bend A t U) x i j=E (x,i)*(U (x,i)*E (x+unitStep i,j)*(U (x,i))⁻¹)*
      ((U (x,i)*U (x+unitStep i,j)*(U (x+unitStep j,i))⁻¹)*(E (x+unitStep j,i))⁻¹*(U (x,i)*U (x+unitStep i,j)*(U (x+unitStep j,i))⁻¹)⁻¹)*
      (plaquette U x i j*(E (x,j))⁻¹*(plaquette U x i j)⁻¹)*plaquette U x i j := by
    simp only [plaquette,bend,hE]; group
  rw [q]
  change (E (x,i)).val*(U (x,i)*E (x+unitStep i,j)*(U (x,i))⁻¹).val*(_*_*_ : SU2).val*(_*_*_ : SU2).val*_=_
  rw [f,c _ _ _ (f _),c _ _ _ (f' _),c _ _ _ (f' _),turn_neg,turn_neg]; rfl
/-- The second derivative of the Wilson action. -/
theorem action_second (U : GaugeField N) (A : LinkField N) :
    Second (fun t => wilsonAction (bend A t U)) (∑ x, ∑ i, ∑ j, if i<j then plaquetteEnergy U A x i j else 0) := by
  unfold wilsonAction
  refine Second.sum _ fun x => Second.sum _ fun i => Second.sum _ fun j => ?_
  split_ifs
  · simp only [bend_plaquette]; exact bending_second _ _ _ _ _
  · exact second_zero

/-! ## The average and the energy -/
open Classical in
/-- The change of the average of the gauge field over the cells of side `b`, on fields that vanish on the links of the tree. For a base point `y`
it is the mean, over the sites of the cell, of the sum of the changes on the `b` links in direction `i` that start there, transported to `y`. -/
def gaugeAverage (b : ℕ) (U : GaugeField N) (A : LinkField N) (y : Lattice N) (i : Fin 4) : Two :=
  if ∀ j, offset b y j=0 then ((b:ℝ)^4)⁻¹ • ∑ d : Fin 4 → Fin b, ∑ k ∈ Finset.range b,
    turn (frame b U (y+cellPoint d)*line U (y+cellPoint d) i k) (linkMatrix A (y+cellPoint d+k • unitStep i,i)) else 0
open Classical in
/-- The energy: the second derivative of the Wilson action, the square of the change of the average, and the square of the field on
the links of the tree, which fixes the gauge inside the cells. -/
def gaugeEnergy (b : ℕ) (U : GaugeField N) (A : LinkField N) : ℝ :=
  deriv (deriv fun t => wilsonAction (bend A t U)) 0+
  ∑ x, ∑ i, ((trace (gaugeAverage b U A x i*gaugeAverage b U A x i)).re/2+if TreeLink b x i then ∑ a, A (x,i,a)^2 else 0)
/-- The matrix of the energy. -/
def gaugeForm (b : ℕ) (U : GaugeField N) : Matrix (Lattice N × Fin 4 × Fin 3) (Lattice N × Fin 4 × Fin 3) ℂ := of fun p q =>
  (((gaugeEnergy b U (Pi.single p 1+Pi.single q 1)-gaugeEnergy b U (Pi.single p 1)-gaugeEnergy b U (Pi.single q 1))/2 : ℝ) : ℂ)
open Classical in
/-- The part of the energy that belongs to the site `x`. -/
def siteEnergy (b : ℕ) (U : GaugeField N) (A : LinkField N) (x : Lattice N) : ℝ := ∑ i, ((∑ j, if i<j then plaquetteEnergy U A x i j else 0)+
  ((trace (gaugeAverage b U A x i*gaugeAverage b U A x i)).re/2+if TreeLink b x i then ∑ a, A (x,i,a)^2 else 0))
lemma energy_sites (b : ℕ) (U : GaugeField N) (A : LinkField N) : gaugeEnergy b U A=∑ x, siteEnergy b U A x := by
  unfold gaugeEnergy siteEnergy
  rw [(action_second U A).deriv,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_add_distrib.symm

/-! ## The energy is a quadratic form -/
/-- `E` is the diagonal of a bilinear form. -/
def Quadratic {ι : Type*} (E : (ι → ℝ) → ℝ) : Prop := ∃ B : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ, ∀ A, E A=B A A
section
variable {ι : Type*}
lemma quadratic_zero : Quadratic fun _ : ι → ℝ => 0 := ⟨0,fun _ => rfl⟩
lemma Quadratic.add {E F : (ι → ℝ) → ℝ} (h : Quadratic E) (k : Quadratic F) : Quadratic fun A => E A+F A := by
  obtain ⟨B,b⟩ := h; obtain ⟨C,c⟩ := k
  exact ⟨B+C,fun A => by dsimp only; rw [b,c]; rfl⟩
lemma Quadratic.mul {E : (ι → ℝ) → ℝ} (h : Quadratic E) (r : ℝ) : Quadratic fun A => E A*r := by
  obtain ⟨B,b⟩ := h
  exact ⟨r • B,fun A => by dsimp only; rw [b,mul_comm]; rfl⟩
lemma Quadratic.sum {κ : Type*} (s : Finset κ) {E : κ → (ι → ℝ) → ℝ} (h : ∀ k, Quadratic (E k)) : Quadratic fun A => ∑ k ∈ s, E k A := by
  choose B b using h
  exact ⟨∑ k ∈ s, B k,fun A => by simp [b]⟩
/-- A function that respects sums and real multiples. -/
def Linear' {V : Type*} [AddCommGroup V] [Module ℝ V] (f : (ι → ℝ) → V) : Prop := (∀ A B, f (A+B)=f A+f B) ∧ ∀ (c : ℝ) A, f (c • A)=c • f A
lemma quadratic_trace {f g : (ι → ℝ) → Two} (hf : Linear' f) (hg : Linear' g) (P : Two) : Quadratic fun A => (trace (f A*g A*P)).re :=
  ⟨LinearMap.mk₂ ℝ (fun A B => (trace (f A*g B*P)).re) (fun A B C => by rw [hf.1,add_mul,add_mul,trace_add,Complex.add_re])
    (fun c A B => by rw [hf.2,smul_mul_assoc,smul_mul_assoc,trace_smul,Complex.smul_re])
    (fun A B C => by rw [hg.1,mul_add,add_mul,trace_add,Complex.add_re]) (fun c A B => by rw [hg.2,mul_smul_comm,smul_mul_assoc,trace_smul,Complex.smul_re]),fun A => rfl⟩
lemma quadratic_square {f : (ι → ℝ) → ℝ} (hf : Linear' f) : Quadratic fun A => f A^2 :=
  ⟨LinearMap.mk₂ ℝ (fun A B => f A*f B) (fun A B C => by rw [hf.1,add_mul]) (fun c A B => by rw [hf.2,smul_mul_assoc])
    (fun A B C => by rw [hf.1,mul_add]) (fun c A B => by rw [hf.2,mul_smul_comm]),fun A => pow_two _⟩
lemma Linear'.turn {f : (ι → ℝ) → Two} (h : Linear' f) (g : SU2) : Linear' fun A => turn g (f A) :=
  ⟨fun A B => by dsimp only; rw [h.1,turn_add],fun c A => by dsimp only; rw [h.2]; simp [Paper.turn]⟩
lemma Linear'.neg {f : (ι → ℝ) → Two} (h : Linear' f) : Linear' fun A => -f A := ⟨fun A B => by dsimp only; rw [h.1,neg_add],fun c A => by dsimp only; rw [h.2,smul_neg]⟩
lemma Linear'.sum {κ : Type*} (s : Finset κ) {f : κ → (ι → ℝ) → Two} (h : ∀ k, Linear' (f k)) : Linear' fun A => ∑ k ∈ s, f k A :=
  ⟨fun A B => by simp only [(h _).1,Finset.sum_add_distrib],fun c A => by simp only [(h _).2,Finset.smul_sum]⟩
lemma Linear'.smul {f : (ι → ℝ) → Two} (h : Linear' f) (r : ℝ) : Linear' fun A => r • f A := ⟨fun A B => by dsimp only; rw [h.1,smul_add],fun c A => by dsimp only; rw [h.2,smul_comm]⟩
lemma linear_zero : Linear' fun _ : ι → ℝ => (0 : Two) := ⟨fun _ _ => (add_zero _).symm,fun c _ => (smul_zero c).symm⟩
end
lemma linkMatrix_linear (e : Lattice N × Fin 4) : Linear' fun A : LinkField N => linkMatrix A e :=
  ⟨fun A B => by simp only [linkMatrix,pauliSum,Pi.add_apply,Complex.ofReal_add,add_smul,Finset.sum_add_distrib],
    fun c A => by simp only [linkMatrix,Pi.smul_apply,smul_eq_mul]; exact pauliSum_smul c _⟩
lemma sides_linear (U : GaugeField N) (x i j) (k : Fin 4) : Linear' fun A : LinkField N => sides U A x i j k := by
  fin_cases k
  · exact linkMatrix_linear _
  · exact (linkMatrix_linear _).turn _
  · exact ((linkMatrix_linear _).turn _).neg
  · exact ((linkMatrix_linear _).turn _).neg
lemma average_linear (b : ℕ) (U : GaugeField N) (y i) : Linear' fun A : LinkField N => gaugeAverage b U A y i := by
  unfold gaugeAverage
  split_ifs
  · exact (Linear'.sum _ fun d => Linear'.sum _ fun k => (linkMatrix_linear _).turn _).smul _
  · exact linear_zero
lemma energy_quadratic (b : ℕ) (U : GaugeField N) : Quadratic (gaugeEnergy b U) := by
  have e : gaugeEnergy b U=fun A => ∑ x, siteEnergy b U A x := funext fun A => energy_sites b U A
  rw [e]
  refine Quadratic.sum _ fun x => Quadratic.sum _ fun i => (Quadratic.sum _ fun j => ?_).add (Quadratic.add ?_ ?_)
  · split_ifs
    · unfold plaquetteEnergy bending
      have t := fun k l => quadratic_trace (sides_linear U x i j k) (sides_linear U x i j l) (plaquette U x i j).val
      have := ((((t 0 0).add (t 1 1)).add (t 2 2)).add (t 3 3)).add ((((((t 0 1).add (t 0 2)).add (t 0 3)).add (t 1 2)).add (t 1 3)).add (t 2 3) |>.mul 2)
      obtain ⟨B,b⟩ := this.mul (1/2)
      refine ⟨B,fun A => (Eq.trans ?_ (b A))⟩
      simp only [add_mul,two_nsmul,trace_add,Complex.add_re]; ring
    · exact quadratic_zero
  · obtain ⟨B,b⟩ := (quadratic_trace (average_linear b U x i) (average_linear b U x i) 1).mul (1/2)
    refine ⟨B,fun A => (Eq.trans ?_ (b A))⟩
    dsimp only; rw [mul_one]; ring
  · split_ifs
    · exact Quadratic.sum _ fun a => quadratic_square ⟨fun _ _ => rfl,fun _ _ => rfl⟩
    · exact quadratic_zero
/-- The matrix represents the energy, also on complex vectors. -/
lemma gaugeForm_energy (b : ℕ) (U : GaugeField N) (x : Lattice N × Fin 4 × Fin 3 → ℂ) :
    (star x ⬝ᵥ gaugeForm b U *ᵥ x).re=gaugeEnergy b U (fun p => (x p).re)+gaugeEnergy b U (fun p => (x p).im) := by
  obtain ⟨B,h⟩ := energy_quadratic b U
  have k : ∀ p q, gaugeForm b U p q=(((B (Pi.single p 1) (Pi.single q 1)+B (Pi.single q 1) (Pi.single p 1))/2 : ℝ) : ℂ) := fun p q => by
    simp only [gaugeForm,of_apply,h,map_add,LinearMap.add_apply]; congr 1; ring
  have e : ∀ u v : Lattice N × Fin 4 × Fin 3 → ℝ, B u v=∑ p, ∑ q, u p*v q*B (Pi.single p 1) (Pi.single q 1) := fun u v => by
    conv_lhs => rw [← Finset.univ_sum_single u,← Finset.univ_sum_single v]
    simp only [map_sum,LinearMap.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    have s : ∀ (p : Lattice N × Fin 4 × Fin 3) (c : ℝ), (Pi.single p c : Lattice N × Fin 4 × Fin 3 → ℝ)=c • Pi.single p 1 := fun p c => by
      rw [← Pi.single_smul]; simp
    rw [s p,s q,map_smul,map_smul,LinearMap.smul_apply]; simp only [smul_eq_mul]; ring
  have a : ∀ p q, (star (x p)*(gaugeForm b U p q*x q)).re=((x p).re*(x q).re+(x p).im*(x q).im)*((B (Pi.single p 1) (Pi.single q 1)+B (Pi.single q 1) (Pi.single p 1))/2) := fun p q => by
    rw [k]; simp only [Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_im]; ring
  have l : (star x ⬝ᵥ gaugeForm b U *ᵥ x).re=∑ p, ∑ q, (star (x p)*(gaugeForm b U p q*x q)).re := by
    simp only [dotProduct,mulVec,Finset.mul_sum,Complex.re_sum,Pi.star_apply]
  rw [l,h,h,e,e]
  simp only [a]
  have sw : ∑ p, ∑ q, ((x p).re*(x q).re+(x p).im*(x q).im)*B (Pi.single q 1) (Pi.single p 1)=∑ p, ∑ q, ((x p).re*(x q).re+(x p).im*(x q).im)*B (Pi.single p 1) (Pi.single q 1) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  calc _ = (∑ p, ∑ q, ((x p).re*(x q).re+(x p).im*(x q).im)*B (Pi.single p 1) (Pi.single q 1)+
        ∑ p, ∑ q, ((x p).re*(x q).re+(x p).im*(x q).im)*B (Pi.single q 1) (Pi.single p 1))/2 := by
        rw [← Finset.sum_add_distrib,Finset.sum_div]; refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_add_distrib,Finset.sum_div]; exact Finset.sum_congr rfl fun q _ => by ring
    _ = ∑ p, ∑ q, ((x p).re*(x q).re+(x p).im*(x q).im)*B (Pi.single p 1) (Pi.single q 1) := by rw [sw]; ring
    _ = _ := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun q _ => by ring
end
end Paper
