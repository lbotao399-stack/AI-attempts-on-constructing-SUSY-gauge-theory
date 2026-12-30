import Paper.GluinoGap

/-! # Decay and locality of the gluino form -/
set_option linter.unusedSectionVars false
namespace Paper
open Matrix Complex
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {N : ℕ+}

/-! ## Distances inside a cell -/
lemma cast_abs (k : ℕ) : ((k : ZMod N.val).valMinAbs).natAbs ≤ k := by
  rw [ZMod.valMinAbs_natAbs_eq_min]
  exact (min_le_left _ _).trans (by rw [ZMod.val_natCast]; exact Nat.mod_le _ _)
lemma distance_le {x y : Lattice N} {l : ℕ} (h : ∀ i, ∃ k : ℕ, k ≤ l ∧ (x i=y i+(k : ZMod N.val) ∨ y i=x i+(k : ZMod N.val))) : distance x y ≤ l := by
  refine Finset.sup_le fun i _ => ?_
  obtain ⟨k,hk,e | e⟩ := h i
  · change ((x i-y i).valMinAbs).natAbs ≤ l
    rw [e,add_sub_cancel_left]; exact (cast_abs k).trans hk
  · change ((x i-y i).valMinAbs).natAbs ≤ l
    rw [e,show x i-(x i+(k : ZMod N.val))=-(k : ZMod N.val) by ring,ZMod.natAbs_valMinAbs_neg]; exact (cast_abs k).trans hk
lemma smul_step (k : ℕ) (i j : Fin 4) : (k • (unitStep i : Lattice N)) j=if j=i then (k : ZMod N.val) else 0 := by
  change k • (unitStep i : Lattice N) j=_
  by_cases h : j=i <;> simp [unitStep,h]
section
variable {G : Type*} [Group G]
lemma line_congr {W W' : Lattice N × Fin 4 → G} (x i) : ∀ k, (∀ l < k, W (x+l • unitStep i,i)=W' (x+l • unitStep i,i)) → line W x i k=line W' x i k
  | 0,_ => rfl
  | k+1,h => by rw [line,line,line_congr x i k fun l hl => h l (by omega),h k (by omega)]
/-- The frame at `x` depends only on the links in the cell of `x`. -/
lemma frame_congr {b : ℕ} (hb : 0<b) {W W' : Lattice N × Fin 4 → G} (x : Lattice N) (h : ∀ y i, distance x y ≤ b → W (y,i)=W' (y,i)) : frame b W x=frame b W' x := by
  have o : ∀ i, offset b x i<b := fun i => Nat.mod_lt _ hb
  have k : ∀ i : Fin 4, line W (corner b x i.val) i (offset b x i)=line W' (corner b x i.val) i (offset b x i) := fun i => by
    refine line_congr _ i _ fun l hl => h _ _ (distance_le fun j => ?_)
    have e : (corner b x i.val+l • unitStep i : Lattice N) j=corner b x i.val j+if j=i then (l : ZMod N.val) else 0 := by rw [← smul_step]; rfl
    rw [e]; unfold corner
    rcases lt_trichotomy j i with q | q | q
    · refine ⟨0,by omega,Or.inl ?_⟩; rw [if_pos (by omega),if_neg q.ne]; simp
    · subst q
      refine ⟨offset b x j-l,by have := o j; omega,Or.inl ?_⟩
      rw [if_neg (by omega),if_pos rfl,Nat.cast_sub hl.le]; ring
    · refine ⟨offset b x j,(o j).le,Or.inl ?_⟩; rw [if_neg (by omega),if_neg q.ne']; ring
  have k0 := k 0; have k1 := k 1; have k2 := k 2; have k3 := k 3
  simp only [Fin.val_zero,Fin.val_one,Fin.val_two,show (3:Fin 4).val=3 from rfl] at k0 k1 k2 k3
  unfold frame; rw [k0,k1,k2,k3]
end
lemma cell_distance {b : ℕ} (y : Lattice N) (d e : Fin 4 → Fin b) : distance (y+cellPoint d) (y+cellPoint e) ≤ b := by
  refine distance_le fun i => ?_
  rcases le_total (d i).val (e i).val with h | h
  · refine ⟨(e i).val-(d i).val,by have := (e i).isLt; omega,Or.inr ?_⟩
    change y i+((e i).val : ZMod N.val)=y i+((d i).val : ZMod N.val)+_
    rw [Nat.cast_sub h]; ring
  · refine ⟨(d i).val-(e i).val,by have := (d i).isLt; omega,Or.inl ?_⟩
    change y i+((d i).val : ZMod N.val)=y i+((e i).val : ZMod N.val)+_
    rw [Nat.cast_sub h]; ring

/-- A bounded form of finite range has exponential decay and depends locally on the gauge field. -/
lemma finite_range {σ : Type} {B ρ : ℝ} (hB : 0 ≤ B) (h0 : 0<ρ) (h1 : ρ<1) (l : ℕ) {S : Set (GaugeField N)}
    {K : GaugeField N → Matrix (Lattice N × σ) (Lattice N × σ) ℂ} (b : ∀ U ∈ S, ∀ p q, ‖K U p q‖ ≤ B) (z : ∀ U ∈ S, ∀ p q, l<distance p.1 q.1 → K U p q=0)
    (a : ∀ U ∈ S, ∀ V ∈ S, ∀ p q, AgreeNear p.1 l U V → K U p q=K V p q) :
    (∀ U ∈ S, ∀ p q, ‖K U p q‖ ≤ (2*B*(ρ⁻¹)^l)*ρ^distance p.1 q.1) ∧
    ∀ U ∈ S, ∀ V ∈ S, ∀ p q R, AgreeNear p.1 R U V → ‖K U p q-K V p q‖ ≤ (2*B*(ρ⁻¹)^l)*ρ^R := by
  have k : ∀ m ≤ l, 1 ≤ (ρ⁻¹)^l*ρ^m := fun m hm => by
    rw [inv_pow,inv_mul_eq_div,one_le_div (by positivity)]; exact pow_le_pow_of_le_one h0.le h1.le hm
  constructor
  · intro U hU p q
    rcases le_or_gt (distance p.1 q.1) l with h | h
    · calc _ ≤ 2*B*1 := (b U hU p q).trans (by linarith)
        _ ≤ 2*B*((ρ⁻¹)^l*ρ^distance p.1 q.1) := by gcongr; exact k _ h
        _ = _ := by ring
    · rw [z U hU p q h,norm_zero]; positivity
  · intro U hU V hV p q R h
    rcases le_or_gt l R with r | r
    · rw [a U hU V hV p q fun y i d => h y i (d.trans r),sub_self,norm_zero]; positivity
    · calc _ ≤ 2*B*1 := (norm_sub_le _ _).trans (by linarith [b U hU p q,b V hV p q])
        _ ≤ 2*B*((ρ⁻¹)^l*ρ^R) := by gcongr; exact k _ r.le
        _ = _ := by ring

/-! ## The average -/
lemma unitary_entry (g : unitaryGroup (Fin 3) ℂ) (a c) : ‖g.val a c‖ ≤ 1 := entry_norm_bound_of_unitary g.property a c
lemma average_entry {b : ℕ} (hb : 0<b) (cut : Lattice N) (U : GaugeField N) (p q : Component N) : ‖gluinoAverage b cut U p q‖ ≤ ((b:ℝ)^4)⁻¹*∑ d : Fin 4 → Fin b, if p.1+cellPoint d=q.1 then 1 else 0 := by
  simp only [gluinoAverage,of_apply]
  split_ifs with h
  · rw [norm_mul,norm_inv,norm_pow,Complex.norm_natCast]
    gcongr
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
    split_ifs
    · exact unitary_entry _ _ _
    · simp
  · simp only [norm_zero]; positivity
lemma average_le {b : ℕ} (hb : 0<b) (cut : Lattice N) (U : GaugeField N) (p q : Component N) : ‖gluinoAverage b cut U p q‖ ≤ 1 := by
  refine (average_entry hb cut U p q).trans ?_
  have : ∑ d : Fin 4 → Fin b, (if p.1+cellPoint d=q.1 then (1:ℝ) else 0) ≤ (b:ℝ)^4 := by
    refine (Finset.sum_le_card_nsmul _ _ 1 fun d _ => by split_ifs <;> norm_num).trans (le_of_eq (by simp))
  have b0 : (0:ℝ)<b := by exact_mod_cast hb
  rw [inv_mul_le_iff₀ (by positivity),mul_one]; exact this
lemma average_column {b : ℕ} (hb : 0<b) (cut : Lattice N) (U : GaugeField N) (q : Component N) : ∑ p, ‖gluinoAverage b cut U p q‖ ≤ 12 := by
  have b0 : (0:ℝ)<b := by exact_mod_cast hb
  calc _ ≤ ∑ p : Component N, ((b:ℝ)^4)⁻¹*∑ d : Fin 4 → Fin b, (if p.1+cellPoint d=q.1 then (1:ℝ) else 0) := Finset.sum_le_sum fun p _ => average_entry hb cut U p q
    _ = ((b:ℝ)^4)⁻¹*∑ d : Fin 4 → Fin b, ∑ p : Component N, (if p.1+cellPoint d=q.1 then (1:ℝ) else 0) := by rw [← Finset.mul_sum,Finset.sum_comm]
    _ = ((b:ℝ)^4)⁻¹*∑ d : Fin 4 → Fin b, 12 := by
      congr 1; refine Finset.sum_congr rfl fun d _ => ?_
      rw [Fintype.sum_prod_type]
      have : ∀ x : Lattice N, (x+cellPoint d=q.1)=(x=q.1-cellPoint d) := fun x => propext eq_sub_iff_add_eq.symm
      simp only [this,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
      simp
    _ = 12 := by simp; field_simp
/-- The average depends only on the links in the cell. -/
lemma average_congr {b : ℕ} (hb : 0<b) (cut : Lattice N) {U V : GaugeField N} (p q : Component N) (h : AgreeNear q.1 b U V) : gluinoAverage b cut U p q=gluinoAverage b cut V p q := by
  have e : frame b (gluinoLink cut U) q.1=frame b (gluinoLink cut V) q.1 := by
    refine frame_congr hb q.1 fun y i d => ?_
    have : U (y,i)=V (y,i) := h y i d
    simp only [gluinoLink,this]
  simp only [gluinoAverage,of_apply,e]
lemma square_entry (b : ℕ) (cut : Lattice N) (U : GaugeField N) (p q : Component N) : (star (gluinoAverage b cut U)*gluinoAverage b cut U : FieldOp N) p q=
    ∑ r, star (gluinoAverage b cut U r p)*gluinoAverage b cut U r q := rfl
lemma average_support {b : ℕ} (cut : Lattice N) (U : GaugeField N) (r p : Component N) (h : gluinoAverage b cut U r p ≠ 0) : ∃ d : Fin 4 → Fin b, r.1+cellPoint d=p.1 := by
  by_contra k; push Not at k
  apply h; simp only [gluinoAverage,of_apply]
  simp [k]
/-- The square of the average is bounded, has finite range and depends locally on the gauge field. -/
lemma square_range {b : ℕ} (hb : 0<b) (cut : Lattice N) :
    (∀ (U : GaugeField N) p q, ‖(star (gluinoAverage b cut U)*gluinoAverage b cut U : FieldOp N) p q‖ ≤ 12) ∧
    (∀ (U : GaugeField N) p q, 2*b<distance p.1 q.1 → (star (gluinoAverage b cut U)*gluinoAverage b cut U : FieldOp N) p q=0) ∧
    ∀ (U V : GaugeField N) p q, AgreeNear p.1 (2*b) U V →
      (star (gluinoAverage b cut U)*gluinoAverage b cut U : FieldOp N) p q=(star (gluinoAverage b cut V)*gluinoAverage b cut V : FieldOp N) p q := by
  have near : ∀ (U : GaugeField N) (r p q : Component N), gluinoAverage b cut U r p ≠ 0 → gluinoAverage b cut U r q ≠ 0 → distance p.1 q.1 ≤ b := fun U r p q h k => by
    obtain ⟨d,hd⟩ := average_support cut U r p h; obtain ⟨e,he⟩ := average_support cut U r q k
    rw [← hd,← he]; exact cell_distance _ d e
  refine ⟨fun U p q => ?_,fun U p q h => ?_,fun U V p q h => ?_⟩
  · rw [square_entry]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun r _ => ?_).trans (average_column hb cut U p))
    rw [norm_mul,norm_star]; exact mul_le_of_le_one_right (norm_nonneg _) (average_le hb cut U r q)
  · rw [square_entry]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_contra k
    have := near U r p q (fun z => k (by rw [z]; simp)) (fun z => k (by rw [z]; simp))
    omega
  · rw [square_entry,square_entry]
    refine Finset.sum_congr rfl fun r _ => ?_
    have a : gluinoAverage b cut U r p=gluinoAverage b cut V r p := average_congr hb cut r p fun y i d => h y i (d.trans (by omega))
    rw [a]
    by_cases c : gluinoAverage b cut V r p=0
    · rw [c]; simp
    by_cases e : distance p.1 q.1 ≤ b
    · rw [average_congr hb cut r q (h.mono (by omega))]
    · have u : gluinoAverage b cut U r q=0 := by by_contra k; exact e (near U r p q (by rw [a]; exact c) k)
      have v : gluinoAverage b cut V r q=0 := by by_contra k; exact e (near V r p q c k)
      rw [u,v]

/-! ## The overlap operator -/
lemma half_rate : ∃ ρ : ℝ, 0<ρ ∧ ρ<1 ∧ ρ^2=511/512 := ⟨√(511/512),by positivity,by rw [Real.sqrt_lt' one_pos]; norm_num,Real.sq_sqrt (by norm_num)⟩
lemma overlap_local (cut : Lattice N) (U V : GaugeField N) (hU : Regular U) (hV : Regular V) (p q : Component N) (k : ℕ) (h : AgreeNear p.1 (1+k*2) U V) :
    ‖overlap cut U p q-overlap cut V p q‖ ≤ 512*(511/512:ℝ)^k := by
  rw [← overlap_is cut U hU,← overlap_is cut V hV,overlap_split,overlap_split,Matrix.add_apply,Matrix.add_apply,add_sub_add_left_eq_sub,
    ← Matrix.sub_apply,← Matrix.mul_sub,chirality_mul]
  exact (YM.CF.Lat.locality adjointHom cut U (plaq_regular U hU) p q k).2 V (plaq_regular V hV) fun e he _ => h e.1 e.2 he
/-- Decay and locality of the gluino form. -/
lemma gluino_decay {b : ℕ} (hb : 0<b) : ∃ C ρ : ℝ, 0<C ∧ 0<ρ ∧ ρ<1 ∧ ∀ (N : ℕ+) (cut : Lattice N),
    (∀ U : GaugeField N, Regular U → ∀ p q, ‖gluinoForm b cut U p q‖ ≤ C*ρ^distance p.1 q.1) ∧
    ∀ U V : GaugeField N, Regular U → Regular V → ∀ p q R, AgreeNear p.1 R U V → ‖gluinoForm b cut U p q-gluinoForm b cut V p q‖ ≤ C*ρ^R := by
  obtain ⟨ρ,h0,h1,h2⟩ := half_rate
  have r1 : 1 ≤ ρ⁻¹ := (one_le_inv₀ h0).mpr h1.le
  -- half steps
  have step : ∀ m k : ℕ, m ≤ 2*k+2 → (511/512:ℝ)^k ≤ ρ⁻¹^2*ρ^m := fun m k h => by
    rw [← h2,← pow_mul,inv_pow,inv_mul_eq_div,le_div_iff₀ (by positivity),← pow_add]
    exact pow_le_pow_of_le_one h0.le h1.le (by omega)
  refine ⟨512*ρ⁻¹^2+2*12*(ρ⁻¹)^(2*b),ρ,by positivity,h0,h1,fun N cut => ?_⟩
  obtain ⟨s1,s2,s3⟩ := square_range (N:=N) hb cut
  obtain ⟨f1,f2⟩ := finite_range (S:=Set.univ) (K:=fun U => star (gluinoAverage b cut U)*gluinoAverage b cut U) (by norm_num : (0:ℝ) ≤ 12) h0 h1 (2*b)
    (fun U _ => s1 U) (fun U _ => s2 U) (fun U _ V _ => s3 U V)
  constructor
  · intro U hU p q
    unfold gluinoForm; rw [Matrix.add_apply,add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ (f1 U trivial p q))
    refine ((step02 cut U hU).2.2.2.2 p q).trans ?_
    calc _ ≤ 512*(ρ⁻¹^2*ρ^distance p.1 q.1) := by gcongr; · norm_num
                                                  · exact step _ _ (by omega)
      _ = _ := by ring
  · intro U V hU hV p q R h
    unfold gluinoForm; rw [Matrix.add_apply,Matrix.add_apply,add_sub_add_comm,add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ (f2 U trivial V trivial p q R h))
    rcases Nat.eq_zero_or_pos R with z | z
    · subst z
      refine (norm_sub_le _ _).trans ((add_le_add (entry_near cut U hU p q) (entry_near cut V hV p q)).trans ?_)
      have := one_le_pow₀ (n:=2) r1
      rw [pow_zero,mul_one]; linarith
    · refine (overlap_local cut U V hU hV p q ((R-1)/2) (fun y i d => h y i (d.trans (by omega)))).trans ?_
      rw [mul_assoc]; gcongr; exact step _ _ (by omega)
end
end Paper
