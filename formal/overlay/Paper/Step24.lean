import Paper.Supervariation

/-! # Step 24: the lattice identity of supersymmetry -/
set_option linter.unusedSectionVars false
namespace Paper
open Matrix Complex MeasureTheory Module
open scoped Matrix.Norms.L2Operator ComplexOrder Topology
noncomputable section
variable {N : ℕ+}

/-- A continuously differentiable cutoff. A class function on `SU(2)` is a function of the trace. -/
structure IsSmoothCutoff (c : SU2 → ℝ) : Prop extends IsCutoff c where
  smooth : ∃ k : ℝ → ℝ, ContDiff ℝ 1 k ∧ ∀ g, c g = k (trace g.val).re
/-- The sign convention of the gluino in the target theorem. -/
def opposite (N : ℕ+) : Lattice N := fun _ => ((N.val/2 : ℕ) : ZMod N.val)
/-- The lattice supercurrent `S^μ_α(x) = ∑ F_{ρσ} (γ_ρ γ_σ γ_μ λ)_α`. -/
def current (x : Lattice N) (μ α : Fin 4) (U : GaugeField (N*2)) : Grassmann N :=
  ∑ ρ, ∑ σ, ∑ s, (gamma ρ * gamma σ * gamma μ) α s • latticeField x U (.strength ρ σ s)
/-- The breaking term: the variation of the action minus the lattice divergence of the supercurrent. -/
def breaking (β : ℝ) (w : Weight N) (x : Lattice N) (α : Fin 4) (U : GaugeField (N*2)) : Grassmann N :=
  response (opposite N) w β x α U - (β/4 : ℂ) • ∑ μ, (current x μ α U - current (x - unitStep μ) μ α U)

/-! ## Smooth functions -/
section
/-- The trace of a plaquette as a function of the link matrices. -/
def loopMatrix (x : Lattice N) (i j : Fin 4) (M : Lattice N × Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  M (x,i)*M (x+unitStep i,j)*star (M (x,j)*M (x+unitStep j,i))
lemma loop_smooth (x : Lattice N) (i j) : ContDiff ℝ 1 (loopMatrix x i j) := by
  unfold loopMatrix
  have s : ContDiff ℝ 1 (star : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ) := (starL' ℝ : Matrix (Fin 2) (Fin 2) ℂ ≃L[ℝ] _).contDiff
  have p : ∀ e, ContDiff ℝ 1 fun M : Lattice N × Fin 4 → Matrix (Fin 2) (Fin 2) ℂ => M e := fun e => contDiff_apply _ _ e
  exact ((p _).mul (p _)).mul (s.comp ((p _).mul (p _)))
lemma loop_is (x : Lattice N) (i j) (U : GaugeField N) : (plaquette U x i j).val=loopMatrix x i j fun e => (U e).val := rfl
lemma trace_smooth (A : Matrix (Fin 2) (Fin 2) ℂ) : ContDiff ℝ 1 fun M : Matrix (Fin 2) (Fin 2) ℂ => trace (A*M) := by
  have := ((Matrix.traceLinearMap (Fin 2) ℝ ℂ) ∘ₗ LinearMap.mulLeft ℝ A).toContinuousLinearMap.contDiff (n:=1)
  exact this
lemma strength_smooth (x : Lattice N) (ρ σ a) : Smooth fun U : GaugeField (N*2) => fieldStrength U x ρ σ a :=
  smooth_scalar (Ψ:=fun M => trace (pauli a*loopMatrix (fineSite x) ρ σ M)/(2*I)) (((trace_smooth _).comp (loop_smooth _ _ _)).div_const _) fun _ => rfl
lemma shift_smooth (s a) (x : Lattice N) (α : Fin 4) (β : ℝ) : Smooth (gluinoShift β x α s a) := by
  refine (?_ : Smooth fun U => ∑ ρ, ∑ σ, fieldStrength U x ρ σ a*(gamma ρ*gamma σ*chargeConj) α s).map (LinearMap.mulLeft ℂ (-(β/2)))
  exact Smooth.sum _ fun ρ => Smooth.sum _ fun σ => (strength_smooth x ρ σ a).map (LinearMap.mulRight ℂ _)
lemma wilson_smooth (β : ℝ) {c : SU2 → ℝ} (h : IsSmoothCutoff c) : Smooth fun U : GaugeField N => (wilsonWeight β c U:ℂ) := by
  obtain ⟨k,s,e⟩ := h.smooth
  refine smooth_scalar (Ψ:=fun M => ((∏ p : Lattice N × Fin 4 × Fin 4, if p.2.1<p.2.2 then
    Real.exp (β/2*(trace (1*loopMatrix p.1 p.2.1 p.2.2 M)).re)*k (trace (1*loopMatrix p.1 p.2.1 p.2.2 M)).re else 1 : ℝ):ℂ)) ?_ fun U => ?_
  · refine ofRealCLM.contDiff.comp (contDiff_prod fun p _ => ?_)
    have t : ContDiff ℝ 1 fun M : Lattice N × Fin 4 → Matrix (Fin 2) (Fin 2) ℂ => (trace (1*loopMatrix p.1 p.2.1 p.2.2 M)).re :=
      reCLM.contDiff.comp ((trace_smooth 1).comp (loop_smooth _ _ _))
    split_ifs
    · exact (Real.contDiff_exp.comp (contDiff_const.mul t)).mul (s.comp t)
    · exact contDiff_const
  · simp only [one_mul,wilsonWeight,e,loop_is]
end

/-! ## Contact terms -/
section
lemma linkSlope_const (e a) (y : Grassmann N) (U : GaugeField (N*2)) : linkSlope e a (fun _ => y) U=0 := (smooth_const y).slope_eq (slope_const y)
lemma deriv_mul {n : Type*} [Fintype n] [DecidableEq n] (p : n) (x y : Grass n) : deriv p (x*y)=x*deriv p y+deriv p x*subst (-1 : Matrix n n ℂ) y := by
  induction y using grass_induction generalizing x with
  | one => simp [deriv_one]
  | add y z hy hz => rw [mul_add,map_add,hy,hz,map_add,map_add,mul_add,mul_add]; abel
  | smul c y hy => rw [mul_smul_comm,map_smul,hy,map_smul,map_smul,mul_smul_comm,mul_smul_comm,smul_add]
  | mul y q hy =>
    rw [← mul_assoc,deriv_gen,hy,deriv_gen,map_mul,subst_gen]
    have : ∑ r, (-1 : Matrix n n ℂ) q r • (gen r : Grass n)=-gen q := by
      rw [Finset.sum_eq_single q (fun r _ h => by simp [Matrix.one_apply_ne h.symm]) (fun h => absurd (Finset.mem_univ q) h)]
      simp
    rw [this]
    split_ifs <;> noncomm_ring
lemma field_turn (y : Grassmann N) (x : Lattice N) (α μ a) : y*turnField x α μ a=turnField x α μ a*subst (-1 : FieldOp N) y := by
  unfold turnField
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_smul_comm,smul_mul_assoc]; exact congrArg _ (swap_involute y (x,s,a))
variable {A B : GaugeField (N*2) → Grassmann N}
lemma linkSlope_mul (hA : Smooth A) (hB : Smooth B) (e a) (U) : linkSlope e a (fun U => A U*B U) U=linkSlope e a A U*B U+A U*linkSlope e a B U := by
  have := (hA.slope e a U).mul (hB.slope e a U)
  simp only [turnLink_zero] at this
  exact (hA.mul hB).slope_eq this
/-- The variation of a product. -/
theorem variation_mul (hA : Smooth A) (hB : Smooth B) (β : ℝ) (x : Lattice N) (α : Fin 4) (U) :
    variation β x α (fun U => A U*B U) U=A U*variation β x α B U+variation β x α A U*subst (-1 : FieldOp N) (B U) := by
  unfold variation
  simp only [linkSlope_mul hA hB,deriv_mul,add_mul,mul_add,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul,smul_add,mul_smul_comm,smul_mul_assoc]
  simp only [mul_assoc,field_turn (B U)]
  abel
lemma strength_far {x y : Lattice N} (h : x ≠ y) (ρ σ s μ a) (U) : linkSlope (fineSite x,μ) a (fun U => latticeField y U (.strength ρ σ s)) U=0 := by
  have k : ∀ t, latticeField y (turnLink (fineSite x,μ) a t U) (.strength ρ σ s)=latticeField y U (.strength ρ σ s) := fun t => by
    have n1 : ∀ i j, (fineSite y+unitStep i,j) ≠ (fineSite x,μ) := fun i j q => site_odd x y i (congrArg Prod.fst q)
    have n2 : ∀ j, (fineSite y,j) ≠ (fineSite x,μ) := fun j q => h (site_injective (congrArg Prod.fst q)).symm
    have : plaquette (turnLink (fineSite x,μ) a t U) (fineSite y) ρ σ=plaquette U (fineSite y) ρ σ := by
      simp only [plaquette,turnLink,Function.update_of_ne (n1 _ _),Function.update_of_ne (n2 _)]
    simp only [latticeField,fieldStrength,this]
  have sm : Smooth fun U : GaugeField (N*2) => latticeField y U (.strength ρ σ s) :=
    Smooth.sum _ fun b => (strength_smooth y ρ σ b).smul (smooth_const _)
  refine sm.slope_eq ?_
  simp only [k]; exact slope_const _
/-- The variation of a field at another site vanishes. -/
theorem variation_far {x y : Lattice N} (h : x ≠ y) (β : ℝ) (α : Fin 4) (l : Field) (U) : variation β x α (fun U => latticeField y U l) U=0 := by
  have g : ∀ s a s' a', deriv (x,s,a) (gluino (y,s',a') : Grassmann N)=0 := fun s a s' a' => by
    have := deriv_gen (x,s,a) (y,s',a') (1 : Grassmann N)
    rw [one_mul,deriv_one,zero_mul,sub_zero,if_neg (fun q => h (congrArg Prod.fst q))] at this
    exact this
  have gg : ∀ s a s' a' s'' a'', deriv (x,s,a) (gluino (y,s',a')*gluino (y,s'',a'') : Grassmann N)=0 := fun s a s' a' s'' a'' => by
    rw [deriv_mul,g,g,mul_zero,zero_mul,add_zero]
  unfold variation
  cases l with
  | bilinear u =>
    simp only [latticeField,linkSlope_const,zero_mul,Finset.sum_const_zero,map_sum,map_smul,gg,smul_zero,add_zero]
  | strength ρ σ s =>
    simp only [strength_far h,zero_mul,Finset.sum_const_zero,zero_add]
    simp only [latticeField,map_sum,map_smul,g,smul_zero,Finset.sum_const_zero]
/-- The chiral projection in the bilinear. -/
def half (u : Bool) : Matrix (Fin 4) (Fin 4) ℂ := (1/2:ℂ) • (1+(if u then 1 else -1 : ℂ) • gammaFive)
lemma half_skew (u : Bool) (i j) : (chargeConj*half u) i j=-(chargeConj*half u) j i := by
  unfold half
  fin_cases i <;> fin_cases j <;> cases u <;> simp [chargeConj,gammaFive,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply]
lemma charge_sq : chargeConj*chargeConj=-1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [chargeConj,Matrix.mul_apply,Fin.sum_univ_four]
lemma pick {Y : Type*} [AddCommMonoid Y] (s : Fin 4) (a : Fin 3) (f : Fin 4 → Fin 3 → Y) : ∑ β, ∑ b, (if s=β ∧ a=b then f β b else 0)=f s a := by
  rw [Finset.sum_eq_single s (fun β _ h => Finset.sum_eq_zero fun b _ => if_neg fun q => h q.1.symm) (fun h => absurd (Finset.mem_univ s) h),
    Finset.sum_eq_single a (fun b _ h => if_neg fun q => h q.2.symm) (fun h => absurd (Finset.mem_univ a) h),if_pos ⟨rfl,rfl⟩]
lemma roll {Y A B C D : Type*} [AddCommMonoid Y] [Fintype A] [Fintype B] [Fintype C] [Fintype D] (f : A → B → C → D → Y) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d=∑ c, ∑ d, ∑ b, ∑ a, f a b c d := by
  rw [Finset.sum_comm]
  calc _ = ∑ b, ∑ c, ∑ a, ∑ d, f a b c d := Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ c, ∑ b, ∑ a, ∑ d, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ b, ∑ d, ∑ a, f a b c d := Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun c _ => Finset.sum_comm
lemma bilinear_deriv (x : Lattice N) (u : Bool) (s a) (U) : deriv (x,s,a) (latticeField x U (.bilinear u))=
    (-2:ℂ) • ∑ r, (chargeConj*half u) s r • (gluino (x,r,a) : Grassmann N) := by
  have g : ∀ s' a' s'' a'', deriv (x,s,a) (gluino (x,s',a')*gluino (x,s'',a'') : Grassmann N)=
      (if s=s'' ∧ a=a'' then gluino (x,s',a') else 0)-(if s=s' ∧ a=a' then gluino (x,s'',a'') else 0) := fun s' a' s'' a'' => by
    have h1 := deriv_gen (x,s,a) (x,s'',a'') (gluino (x,s',a') : Grassmann N)
    have h2 := deriv_gen (x,s,a) (x,s',a') (1 : Grassmann N)
    rw [one_mul,deriv_one,zero_mul,sub_zero] at h2
    refine h1.trans ?_
    rw [show gluino (x,s',a')=(gen (x,s',a') : Grassmann N) from rfl,h2,ite_mul,one_mul,zero_mul]
    simp only [Prod.mk.injEq,true_and]; rfl
  change deriv (x,s,a) (∑ α, ∑ β, ∑ b, (chargeConj*half u) α β • (gluino (x,α,b)*gluino (x,β,b)))=_
  simp only [map_sum,map_smul,g,smul_sub,Finset.sum_sub_distrib,smul_ite,smul_zero]
  have e1 : ∑ α, ∑ β, ∑ b, (if s=β ∧ a=b then (chargeConj*half u) α β • (gluino (x,α,b) : Grassmann N) else 0)=
      -∑ r, (chargeConj*half u) s r • gluino (x,r,a) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [half_skew u s α,neg_smul,neg_neg]
    exact pick s a fun β b => (chargeConj*half u) α β • gluino (x,α,b)
  have e2 : ∑ α, ∑ β, ∑ b, (if s=α ∧ a=b then (chargeConj*half u) α β • (gluino (x,β,b) : Grassmann N) else 0)=
      ∑ r, (chargeConj*half u) s r • gluino (x,r,a) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun β _ => pick s a fun α b => (chargeConj*half u) α β • gluino (x,β,b)
  rw [e1,e2]; module
/-- The variation of the bilinear at the same site is `F λ`. -/
theorem variation_bilinear (β : ℝ) (x : Lattice N) (α : Fin 4) (u : Bool) (U) :
    variation β x α (fun U => latticeField x U (.bilinear u)) U=
      -(β:ℂ) • ∑ ρ, ∑ σ, ∑ s, (gamma ρ*gamma σ*half u) α s • latticeField x U (.strength ρ σ s) := by
  have c : ∀ a r, ∑ s, gluinoShift β x α s a U*(-2*(chargeConj*half u) s r)=
      ∑ ρ, ∑ σ, -(β:ℂ)*((gamma ρ*gamma σ*half u) α r*fieldStrength U x ρ σ a) := fun a r => by
    have k : ∀ ρ σ, (gamma ρ*gamma σ*half u) α r=-∑ s, (gamma ρ*gamma σ*chargeConj) α s*(chargeConj*half u) s r := fun ρ σ => by
      rw [← Matrix.mul_apply,← mul_assoc,mul_assoc (gamma ρ*gamma σ),charge_sq,mul_neg,mul_one,neg_mul,Matrix.neg_apply,neg_neg]
    simp only [k,gluinoShift,Finset.sum_mul,Finset.mul_sum,mul_neg,neg_mul]
    calc _ = ∑ s, ∑ ρ, ∑ σ, β*(fieldStrength U x ρ σ a*((gamma ρ*gamma σ*chargeConj) α s*(chargeConj*half u) s r)) :=
          Finset.sum_congr rfl fun s _ => by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun ρ _ => ?_
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun σ _ => by ring
      _ = ∑ ρ, ∑ s, ∑ σ, β*(fieldStrength U x ρ σ a*((gamma ρ*gamma σ*chargeConj) α s*(chargeConj*half u) s r)) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun ρ _ => by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun s _ => by ring
  have z : ∀ μ a, linkSlope (fineSite x,μ) a (fun U : GaugeField (N*2) => latticeField x U (.bilinear u)) U=0 := fun μ a => linkSlope_const _ a _ U
  unfold variation
  simp only [z,zero_mul,Finset.sum_const_zero,zero_add,bilinear_deriv,smul_smul,Finset.smul_sum]
  calc _ = ∑ a, ∑ r, (∑ s, gluinoShift β x α s a U*(-2*(chargeConj*half u) s r)) • (gluino (x,r,a) : Grassmann N) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_smul]
    _ = _ := by
        simp only [c,Finset.sum_smul,latticeField,Finset.smul_sum,smul_smul]
        exact (roll _).trans (Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ =>
          congrArg (· • (gluino (x,r,a) : Grassmann N)) (mul_assoc _ _ _).symm)
lemma field_smooth (x : Lattice N) (l : Field) : Smooth fun U : GaugeField (N*2) => latticeField x U l := by
  cases l with
  | bilinear u => exact smooth_const _
  | strength ρ σ s => exact Smooth.sum _ fun b => (strength_smooth x ρ σ b).smul (smooth_const _)
lemma current_smooth (x : Lattice N) (μ α : Fin 4) : Smooth (current x μ α) :=
  Smooth.sum _ fun ρ => Smooth.sum _ fun σ => Smooth.sum _ fun s =>
    (field_smooth x (.strength ρ σ s)).map ((gamma ρ*gamma σ*gamma μ) α s • LinearMap.id)
end

/-! ## A smooth cutoff -/
section
attribute [local instance] YM.CF.opCStarAlgebra
/-- `‖g - 1‖² = 2 - tr g`. -/
lemma size_trace (g : SU2) : ‖g.val-1‖^2=|2-(trace g.val).re| := by
  obtain ⟨u,d⟩ := mem_specialUnitaryGroup_iff.mp g.property
  have a : star g.val=adjugate g.val := by
    have h1 : g.val*adjugate g.val=1 := by rw [mul_adjugate,d,one_smul]
    calc _ = star g.val*(g.val*adjugate g.val) := by rw [h1,mul_one]
      _ = _ := by rw [← mul_assoc,mem_unitaryGroup_iff'.mp u,one_mul]
  have e : star (g.val-1)*(g.val-1)=((2-(trace g.val).re : ℝ):ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have s : star g.val+g.val=trace g.val • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [a]; ext i j; fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two,trace_fin_two,add_comm]
    have r : trace g.val=((trace g.val).re:ℂ) := by
      have := congrArg trace a
      refine Complex.ext (by simp) ?_
      have t : star (trace g.val)=trace g.val := by
        rw [← trace_conjTranspose]; change trace (star g.val)=_
        rw [a]; simp [adjugate_fin_two,trace_fin_two,add_comm]
      simpa using Complex.conj_eq_iff_im.mp t
    calc _ = star g.val*g.val+1-(star g.val+g.val) := by rw [star_sub,star_one]; noncomm_ring
      _ = _ := by
        rw [mem_unitaryGroup_iff'.mp u,s,r]
        ext i j; simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]; push_cast
        simp only [ofReal_re]; ring
  have n := CStarRing.norm_star_mul_self (x:=g.val-1)
  rw [e,norm_smul,norm_one,mul_one,Complex.norm_real,Real.norm_eq_abs] at n
  rw [sq,n]
/-- Smooth cutoffs exist. -/
theorem smooth_cutoff : ∃ c : SU2 → ℝ, IsSmoothCutoff c := by
  let k : ℝ → ℝ := fun t => expNegInvGlue (t-2+1/1000000)
  have sk : ContDiff ℝ 1 k := (expNegInvGlue.contDiff (n:=1)).comp ((contDiff_id.sub contDiff_const).add contDiff_const)
  have ct : Continuous fun g : SU2 => (trace g.val).re := continuous_re.comp (Continuous.matrix_trace continuous_subtype_val)
  refine ⟨fun g => k (trace g.val).re,⟨⟨sk.continuous.comp ct,fun g => expNegInvGlue.nonneg _,?_,fun g h => ?_,fun g n => ?_⟩,k,sk,fun _ => rfl⟩⟩
  · refine expNegInvGlue.pos_of_pos ?_
    change 0<(trace (1 : Matrix (Fin 2) (Fin 2) ℂ)).re-2+1/1000000
    rw [trace_one]; norm_num
  · have e : trace (h*g*h⁻¹).val=trace g.val := by
      change trace (h.val*g.val*(h⁻¹).val)=_
      have q : (h⁻¹).val*h.val=1 := congrArg Subtype.val (inv_mul_cancel h)
      rw [trace_mul_comm,← mul_assoc,q,one_mul]
    simp only [e]
  · have p : 0<(trace g.val).re-2+1/1000000 := by
      by_contra h
      exact n (expNegInvGlue.zero_of_nonpos (not_lt.mp h))
    have s := size_trace g
    have u : (trace g.val).re ≤ 2 := by
      have b : ∀ i, ‖g.val i i‖ ≤ 1 := fun i => entry_norm_bound_of_unitary (mem_specialUnitaryGroup_iff.mp g.property).1 i i
      rw [trace_fin_two,add_re]
      linarith [(re_le_norm (g.val 0 0)).trans (b 0),(re_le_norm (g.val 1 1)).trans (b 1)]
    rw [abs_of_nonneg (by linarith)] at s
    nlinarith [norm_nonneg (g.val-1)]
end

/-- **Step 24.** Let `δ` be the supersymmetry variation at the site `x` with spinor index `α`.
(1) For every smooth observable the exact identity `⟨δO⟩ = (β/4) ∑_μ ⟨O (S^μ(x) - S^μ(x-μ))⟩ + ⟨O X(x)⟩` holds, where `S` is the
lattice supercurrent and `X` is the explicit breaking term `breaking`.
(2) `δ` is a derivation, with a sign for the parity of the second factor.
(3) The variation of a local field at another site vanishes.
(4) The variation of the bilinear at the same site is the product of the field strength and the gluino, as in the target theorem.
(5) The local fields are smooth, and smooth cutoffs exist. -/
theorem step24 {N : ℕ+} :
    (∀ (β : ℝ) (c : SU2 → ℝ) (h : IsSmoothCutoff c) (x : Lattice N) (α : Fin 4) (O : GaugeField (N*2) → Grassmann N), Smooth O →
      latticeIntegral β c (variation β x α O) =
        β/4 * ∑ μ, (latticeIntegral β c (fun U => O U * current x μ α U) - latticeIntegral β c (fun U => O U * current (x - unitStep μ) μ α U)) +
        latticeIntegral β c fun U => O U * breaking β (wilsonFamily N β h.toIsCutoff) x α U) ∧
    (∀ (β : ℝ) (x : Lattice N) (α : Fin 4) (A B : GaugeField (N*2) → Grassmann N), Smooth A → Smooth B → ∀ U,
      variation β x α (fun U => A U * B U) U = A U * variation β x α B U + variation β x α A U * subst (-1 : FieldOp N) (B U)) ∧
    (∀ (β : ℝ) (x y : Lattice N) (α : Fin 4) (l : Field) U, x ≠ y → variation β x α (fun U => latticeField y U l) U = 0) ∧
    (∀ (β : ℝ) (x : Lattice N) (α : Fin 4) (u : Bool) U, variation β x α (fun U => latticeField x U (.bilinear u)) U =
      -(β:ℂ) • ∑ ρ, ∑ σ, ∑ s, (gamma ρ * gamma σ * half u) α s • latticeField x U (.strength ρ σ s)) ∧
    (∀ (x : Lattice N) (l : Field), Smooth fun U => latticeField x U l) ∧ ∃ c, IsSmoothCutoff c := by
  refine ⟨fun β c h x α O hO => ?_,fun β x α A B hA hB U => variation_mul hA hB β x α U,fun β x y α l U n => variation_far n β α l U,
    fun β x α u U => variation_bilinear β x α u U,field_smooth,smooth_cutoff⟩
  set w := wilsonFamily N β h.toIsCutoff with hw
  have i : ∀ F : GaugeField (N*2) → Grassmann N, latticeIntegral β c F=∫ U, integrand (opposite N) w F U ∂gaugeMeasure (N*2) := fun F => rfl
  obtain ⟨_,ir,e⟩ := variation_identity (opposite N) w (wilson_smooth β h) hO (fun s a x α β => shift_smooth s a x α β) β x α
  have t : ∀ y μ, Integrable (integrand (opposite N) w fun U => O U*current y μ α U) (gaugeMeasure (N*2)) := fun y μ =>
    integrand_integrable _ _ (hO.mul (current_smooth y μ α)).tame
  have q : ∀ U, integrand (opposite N) w (fun U => O U*breaking β w x α U) U=integrand (opposite N) w (fun U => O U*response (opposite N) w β x α U) U-
      β/4*∑ μ, (integrand (opposite N) w (fun U => O U*current x μ α U) U-integrand (opposite N) w (fun U => O U*current (x-unitStep μ) μ α U) U) := fun U => by
    simp only [integrand,breaking,mul_sub,map_sub,mul_smul_comm,map_smul,smul_eq_mul,Finset.mul_sum,map_sum,Finset.sum_sub_distrib]
    congr 1; congr 1 <;> exact Finset.sum_congr rfl fun μ _ => by ring
  have s : ∀ μ, Integrable (fun U => integrand (opposite N) w (fun U => O U*current x μ α U) U-integrand (opposite N) w (fun U => O U*current (x-unitStep μ) μ α U) U) (gaugeMeasure (N*2)) :=
    fun μ => (t x μ).sub (t _ μ)
  simp only [i]
  rw [e]
  simp only [q]
  rw [integral_sub ir ((integrable_finsetSum _ fun μ _ => s μ).const_mul _),integral_const_mul,integral_finsetSum _ fun μ _ => s μ]
  simp only [integral_sub (t x _) (t _ _)]
  ring
end
end Paper
