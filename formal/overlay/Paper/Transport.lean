import Paper.Block

/-! # Averages over cells of side three

Parallel transport along lattice walks, and the maps that average the gauge field and the gluino over cells of
side three. The transport makes both maps gauge covariant. -/
namespace Paper
open Matrix Complex
noncomputable section
variable {N : ℕ+}

/-- One step of a walk: a direction, and `true` for forward. -/
abbrev Step := Fin 4 × Bool
/-- The site reached from `x` by one step. -/
def move (x : Lattice N) (s : Step) : Lattice N := if s.2 then x+unitStep s.1 else x-unitStep s.1
/-- The site reached from `x` by a walk. -/
def arrive (x : Lattice N) : List Step → Lattice N
  | [] => x
  | s::w => arrive (move x s) w
/-- The ordered product of the links along a walk that starts at `x`. -/
def transport (U : GaugeField N) (x : Lattice N) : List Step → SU2
  | [] => 1
  | s::w => (if s.2 then U (x,s.1) else (U (x-unitStep s.1,s.1))⁻¹) * transport U (move x s) w
/-- The walk in the opposite direction. -/
def back (w : List Step) : List Step := (w.map fun s => (s.1,!s.2)).reverse

lemma transport_gauge (t : Lattice N → SU2) (U : GaugeField N) (w : List Step) : ∀ x,
    transport (gaugeTransform t U) x w = t x * transport U x w * (t (arrive x w))⁻¹ := by
  induction w with
  | nil => intro x; simp [transport,arrive]
  | cons s w ih =>
    intro x
    simp only [transport,arrive]
    rw [ih]
    rcases s with ⟨i,b⟩
    cases b
    · simp only [move,gaugeTransform,Bool.false_eq_true,if_false,sub_add_cancel]; group
    · simp only [move,gaugeTransform,if_true]; group
lemma arrive_append (w v : List Step) : ∀ x : Lattice N, arrive x (w++v) = arrive (arrive x w) v := by
  induction w with
  | nil => intro x; rfl
  | cons s w ih => intro x; exact ih _
lemma move_back (x : Lattice N) (i : Fin 4) (b : Bool) : move (move x (i,b)) (i,!b) = x := by
  cases b <;> simp [move]
lemma arrive_back (w : List Step) : ∀ x : Lattice N, arrive (arrive x w) (back w) = x := by
  induction w with
  | nil => intro x; rfl
  | cons s w ih =>
    intro x
    have h : back (s::w) = back w++[(s.1,!s.2)] := by simp [back]
    rw [h,arrive_append]
    change arrive (arrive (arrive (move x s) w) (back w)) _ = x
    rw [ih]; exact move_back x s.1 s.2
lemma move_shift (x a : Lattice N) (s : Step) : move (x+a) s = move x s+a := by
  unfold move; split_ifs <;> abel
lemma arrive_shift (w : List Step) : ∀ x a : Lattice N, arrive (x+a) w = arrive x w+a := by
  induction w with
  | nil => intro x a; rfl
  | cons s w ih => intro x a; change arrive (move (x+a) s) w = _; rw [move_shift,ih]; rfl
lemma arrive_straight (i : Fin 4) : ∀ (k : ℕ) (x : Lattice N), arrive x (List.replicate k (i,true)) = x+k • unitStep i
  | 0,x => by simp [arrive]
  | k+1,x => by
    rw [List.replicate_succ]; change arrive (x+unitStep i) _ = _
    rw [arrive_straight i k,succ_nsmul]; abel

/-- The walk from the center of a cell to its site `d`, with `m` steps for each unit. In each direction `0`, `1`, `2`
stand for the displacements `0`, `1`, `-1`. -/
def toCell (m : ℕ) (d : Fin 4 → Fin 3) : List Step :=
  (List.ofFn fun i : Fin 4 => if d i = 0 then [] else List.replicate m (i,decide (d i = 1))).flatten
/-- The site of the fine gauge lattice that belongs to a site of the coarse one. -/
def centerSite (y : Lattice (N*2)) : Lattice (N*3*2) := fun i => ((3*(y i).val : ℕ) : ZMod (N*3*2 : ℕ+).val)
lemma triple_step {K M : ℕ} [NeZero K] (h : M=3*K) (x : ZMod K) (c : ℕ) : ((3*(x+(c:ZMod K)).val : ℕ) : ZMod M)=((3*x.val : ℕ) : ZMod M)+3*c := by
  have a : (x+(c:ZMod K)).val ≡ x.val+c [MOD K] := by
    rw [← ZMod.natCast_eq_natCast_iff]; push_cast; rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  have b := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (a.mul_left' 3)
  subst h
  rw [b]; push_cast; ring
lemma cast_aux₁ {M : ℕ} (a : ZMod M) : a+3*((1:ℕ):ZMod M)=a+3 • (1 : ZMod M) := by simp
lemma cast_aux₂ {M : ℕ} (a : ZMod M) : a=a+3 • (0 : ZMod M) := by simp
lemma center_step (y : Lattice (N*2)) (i : Fin 4) : centerSite (y+unitStep i) = centerSite y+3 • unitStep i := by
  haveI : NeZero ((N*2 : ℕ+).val) := ⟨(N*2).ne_zero⟩
  have m : (N*3*2 : ℕ+).val=3*(N*2 : ℕ+).val := by simp only [PNat.val_ofNat,PNat.mul_coe]; ring
  funext j
  change _=centerSite y j+3 • (unitStep i : Lattice (N*3*2)) j
  by_cases k : j=i
  · subst k
    have := triple_step m (y j) 1
    simp only [centerSite,Pi.add_apply,unitStep,Pi.single_eq_same]
    rw [Nat.cast_one] at this
    rw [this]; exact cast_aux₁ _
  · have z : ∀ L : ℕ+, (unitStep i : Lattice L) j=0 := fun L => by simp [unitStep,k]
    have : (y+unitStep i : Lattice (N*2)) j=y j := by change y j+(unitStep i : Lattice (N*2)) j=_; rw [z]; exact add_zero _
    simp only [centerSite]; rw [this,z]; exact cast_aux₂ _

/-- The walk from the center of a cell to the center of the next cell in direction `i`, through the site `d`. -/
def crossing (i : Fin 4) (d : Fin 4 → Fin 3) : List Step := toCell 1 d++List.replicate 3 (i,true)++back (toCell 1 d)
lemma arrive_crossing (x : Lattice N) (i : Fin 4) (d) : arrive x (crossing i d) = x+3 • unitStep i := by
  unfold crossing
  rw [arrive_append,arrive_append,arrive_straight,arrive_shift,arrive_back]

/-- The matrices `r g` with `g` in `SU(2)` and `r` real have this form. -/
def Quaternion' (A : Matrix (Fin 2) (Fin 2) ℂ) : Prop := A 1 1 = star (A 0 0) ∧ A 1 0 = -star (A 0 1)
lemma quaternion_su (g : SU2) : Quaternion' g.val := by
  have u := mem_specialUnitaryGroup_iff.mp g.property
  have h : star g.val = adjugate g.val := by
    have a : star g.val * g.val = 1 := mem_unitaryGroup_iff'.mp u.1
    have b : g.val * adjugate g.val = 1 := by rw [mul_adjugate,u.2,one_smul]
    calc _ = star g.val * (g.val * adjugate g.val) := by rw [b,mul_one]
      _ = _ := by rw [← mul_assoc,a,one_mul]
  have e := fun i j => congrFun (congrFun h i) j
  have e00 := e 0 0; have e10 := e 1 0
  rw [adjugate_fin_two] at e00 e10
  simp [star_apply] at e00 e10
  exact ⟨e00.symm,by rw [Complex.star_def,e10,neg_neg]⟩
lemma quaternion_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin 2) (Fin 2) ℂ) (h : ∀ i ∈ s, Quaternion' (f i)) :
    Quaternion' (∑ i ∈ s, f i) := by
  constructor
  · simp only [Matrix.sum_apply,star_sum]; exact Finset.sum_congr rfl fun i hi => (h i hi).1
  · simp only [Matrix.sum_apply,star_sum,← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i hi => (h i hi).2
/-- A sum of elements of `SU(2)` is zero or a positive multiple of an element of `SU(2)`. -/
lemma quaternion_polar (A : Matrix (Fin 2) (Fin 2) ℂ) (h : Quaternion' A) (h0 : A ≠ 0) : ∃ r : ℝ, 0 < r ∧ ∃ g : SU2, A = (r:ℂ) • g.val := by
  set q := Complex.normSq (A 0 0)+Complex.normSq (A 0 1) with hq
  have d : det A = (q:ℂ) := by
    rw [det_fin_two,h.1,h.2,hq]; push_cast
    rw [← Complex.mul_conj,← Complex.mul_conj,Complex.star_def]; ring
  have p : 0 < q := by
    refine lt_of_le_of_ne (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) fun z => h0 ?_
    have a := Complex.normSq_nonneg (A 0 0); have b := Complex.normSq_nonneg (A 0 1)
    have a0 : A 0 0 = 0 := Complex.normSq_eq_zero.mp (by linarith)
    have b0 : A 0 1 = 0 := Complex.normSq_eq_zero.mp (by linarith)
    ext i j; fin_cases i <;> fin_cases j
    · exact a0
    · exact b0
    · change A 1 0 = 0; rw [h.2,b0]; simp
    · change A 1 1 = 0; rw [h.1,a0]; simp
  have r := Real.sqrt_pos.mpr p
  have rr : ((Real.sqrt q:ℝ):ℂ)*(Real.sqrt q:ℝ) = q := by rw [← Complex.ofReal_mul,Real.mul_self_sqrt p.le]
  have r0 : ((Real.sqrt q:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr r.ne'
  have s : star A * A = (q:ℂ) • 1 := by
    have : star A = adjugate A := by
      rw [adjugate_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> simp [star_apply,h.1,h.2]
    rw [this,adjugate_mul,d]
  refine ⟨Real.sqrt q,r,⟨((Real.sqrt q:ℝ):ℂ)⁻¹ • A,mem_specialUnitaryGroup_iff.mpr ⟨mem_unitaryGroup_iff'.mpr ?_,?_⟩⟩,?_⟩
  · rw [star_smul,smul_mul_smul_comm,s,smul_smul,Complex.star_def,map_inv₀,Complex.conj_ofReal,← mul_inv,rr,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr p.ne'),one_smul]
  · rw [det_smul,d,Fintype.card_fin,inv_pow,pow_two,rr,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr p.ne')]
  · change A = _ • (_ • A); rw [smul_smul,mul_inv_cancel₀ r0,one_smul]
lemma polar_unique {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {g h : SU2} (e : (r:ℂ) • g.val = (s:ℂ) • h.val) : g = h := by
  have d := congrArg det e
  rw [det_smul,det_smul,(mem_specialUnitaryGroup_iff.mp g.property).2,(mem_specialUnitaryGroup_iff.mp h.property).2,Fintype.card_fin,mul_one,mul_one] at d
  have : r = s := by
    have : r^2 = s^2 := by exact_mod_cast d
    nlinarith
  subst this
  exact Subtype.ext (smul_right_injective _ (Complex.ofReal_ne_zero.mpr hr.ne') e)

/-- The sum of the transports from `y` to `y+3i` through the sites of the cell. -/
def crossingSum (U : GaugeField (N*3*2)) (y : Lattice (N*2)) (i : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ d : Fin 4 → Fin 3, (transport U (centerSite y) (crossing i d)).val
open Classical in
/-- **The block average of the gauge field**: the sum of the transports, divided by its norm. If the sum vanishes, the
straight transport is used. -/
def blockGauge (U : GaugeField (N*3*2)) : GaugeField (N*2) := fun e =>
  if h : ∃ g : SU2, ∃ r : ℝ, 0 < r ∧ crossingSum U e.1 e.2 = (r:ℂ) • g.val then h.choose
  else transport U (centerSite e.1) (List.replicate 3 (e.2,true))
/-- The exceptional case is the one where the sum vanishes. -/
lemma block_exists (U : GaugeField (N*3*2)) (y : Lattice (N*2)) (i) (h : crossingSum U y i ≠ 0) :
    ∃ g : SU2, ∃ r : ℝ, 0 < r ∧ crossingSum U y i = (r:ℂ) • g.val := by
  obtain ⟨r,hr,g,e⟩ := quaternion_polar _ (quaternion_sum _ _ fun d _ => quaternion_su _) h
  exact ⟨g,r,hr,e⟩
lemma crossing_gauge (t : Lattice (N*3*2) → SU2) (U : GaugeField (N*3*2)) (y : Lattice (N*2)) (i) :
    crossingSum (gaugeTransform t U) y i=(t (centerSite y)).val*crossingSum U y i*((t (centerSite (y+unitStep i)))⁻¹ : SU2).val := by
  unfold crossingSum
  rw [Matrix.mul_sum,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [transport_gauge,arrive_crossing,center_step]; rfl
/-- The block average is gauge covariant. -/
theorem blockGauge_covariant (t : Lattice (N*3*2) → SU2) (U : GaugeField (N*3*2)) :
    blockGauge (gaugeTransform t U) = gaugeTransform (t ∘ centerSite) (blockGauge U) := by
  classical
  funext ⟨y,i⟩
  have inv : ∀ g : SU2, (g⁻¹ : SU2).val*g.val = 1 ∧ g.val*(g⁻¹ : SU2).val = 1 := fun g =>
    ⟨congrArg Subtype.val (inv_mul_cancel g),congrArg Subtype.val (mul_inv_cancel g)⟩
  simp only [gaugeTransform,Function.comp_apply]
  set a := t (centerSite y); set b := t (centerSite (y+unitStep i))
  have c := crossing_gauge t U y i
  by_cases h : ∃ g : SU2, ∃ r : ℝ, 0 < r ∧ crossingSum U y i = (r:ℂ) • g.val
  · have k : ∃ g : SU2, ∃ r : ℝ, 0 < r ∧ crossingSum (gaugeTransform t U) y i = (r:ℂ) • g.val := by
      obtain ⟨g,r,hr,e⟩ := h
      exact ⟨a*g*b⁻¹,r,hr,by rw [c,e,Matrix.mul_smul,Matrix.smul_mul]; rfl⟩
    have e1 : blockGauge (gaugeTransform t U) (y,i) = k.choose := dif_pos k
    have e2 : blockGauge U (y,i) = h.choose := dif_pos h
    rw [e1,e2]
    obtain ⟨r,hr,er⟩ := k.choose_spec; obtain ⟨s,hs,es⟩ := h.choose_spec
    refine polar_unique hr hs ?_
    rw [← er,c]; conv_lhs => rw [es]
    rw [Matrix.mul_smul,Matrix.smul_mul]; rfl
  · have k : ¬∃ g : SU2, ∃ r : ℝ, 0 < r ∧ crossingSum (gaugeTransform t U) y i = (r:ℂ) • g.val := by
      rintro ⟨g,r,hr,e⟩
      refine h ⟨a⁻¹*g*b,r,hr,?_⟩
      have : crossingSum U y i = (a⁻¹ : SU2).val*crossingSum (gaugeTransform t U) y i*b.val := by
        rw [c]
        calc _ = ((a⁻¹ : SU2).val*a.val)*crossingSum U y i*((b⁻¹ : SU2).val*b.val) := by rw [(inv a).1,(inv b).1,one_mul,mul_one]
          _ = _ := by simp only [mul_assoc]; rfl
      rw [this,e,Matrix.mul_smul,Matrix.smul_mul]; rfl
    have e1 : blockGauge (gaugeTransform t U) (y,i) = transport (gaugeTransform t U) (centerSite y) (List.replicate 3 (i,true)) := dif_neg k
    have e2 : blockGauge U (y,i) = transport U (centerSite y) (List.replicate 3 (i,true)) := dif_neg h
    rw [e1,e2,transport_gauge,arrive_straight,← center_step]

/-- The displacement of a site from the center of its cell. -/
def shift : Fin 3 → ℤ := ![0,1,-1]
lemma arrive_piece (m : ℕ) (d : Fin 3) (i : Fin 4) (x : Lattice N) :
    arrive x (if d = 0 then [] else List.replicate m (i,decide (d = 1))) = x+Pi.single i ((m*shift d : ℤ) : ZMod N.val) := by
  have f : ∀ (k : ℕ) (x : Lattice N), arrive x (List.replicate k (i,false)) = x-k • unitStep i := by
    intro k
    induction k with
    | zero => intro x; simp [arrive]
    | succ k ih => intro x; rw [List.replicate_succ]; change arrive (x-unitStep i) _ = _; rw [ih,succ_nsmul]; abel
  have u : ∀ k : ℕ, (k • unitStep i : Lattice N) = Pi.single i (k : ZMod N.val) := by
    intro k; unfold unitStep; rw [← Pi.single_smul]; simp
  fin_cases d
  · simp [arrive,shift]
  · simp only [Fin.mk_one,one_ne_zero,if_false,decide_true]; rw [arrive_straight,u]; simp [shift]
  · have : ((⟨2,by omega⟩ : Fin 3) = 0) = False := by simp
    change arrive x (List.replicate m (i,false)) = _
    rw [f,u,sub_eq_add_neg,← Pi.single_neg]; simp [shift]
lemma arrive_cell (m : ℕ) (d : Fin 4 → Fin 3) (x : Lattice N) :
    arrive x (toCell m d) = fun i => x i+((m*shift (d i) : ℤ) : ZMod N.val) := by
  unfold toCell
  simp only [List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,arrive_append,arrive_piece,arrive]
  funext i
  fin_cases i <;> simp

/-- The site of the fine lattice at position `d` in the cell of `x`. -/
def cellSite (x : Lattice N) (d : Fin 4 → Fin 3) : Lattice (N*3) := fun i => ((3*(x i).val+1+shift (d i) : ℤ) : ZMod (N*3 : ℕ+).val)
lemma double_cast {K M : ℕ} [NeZero K] (h : M=K*2) (z : ℤ) : ((2*((z : ZMod K)).val+1 : ℕ) : ZMod M)=((2*z+1 : ℤ) : ZMod M) := by
  have a : (((z : ZMod K)).val : ℤ) ≡ z [ZMOD K] := by
    rw [← ZMod.intCast_eq_intCast_iff]; push_cast; exact ZMod.natCast_zmod_val _
  have b := (ZMod.intCast_eq_intCast_iff _ _ _).mpr (a.mul_left' (c:=2))
  subst h
  rw [mul_comm K 2]
  push_cast at b ⊢; rw [b]
lemma cast_aux₃ {M : ℕ} (n : ℕ) (t : ℤ) : ((3*(2*n+1) : ℕ) : ZMod M)+(((2:ℕ)*t : ℤ) : ZMod M)=((2*(3*n+1+t)+1 : ℤ) : ZMod M) := by
  push_cast; ring
/-- The walk from the center of a cell to its site `d`, two gauge links for each unit, ends where it should. -/
lemma arrive_site (x : Lattice N) (d : Fin 4 → Fin 3) : arrive (centerSite (fineSite x)) (toCell 2 d) = fineSite (cellSite x d) := by
  haveI : NeZero ((N*3 : ℕ+).val) := ⟨(N*3).ne_zero⟩
  haveI : NeZero ((N*2 : ℕ+).val) := ⟨(N*2).ne_zero⟩
  haveI : NeZero N.val := ⟨N.ne_zero⟩
  have m : (N*3*2 : ℕ+).val=(N*3 : ℕ+).val*2 := rfl
  rw [arrive_cell]
  funext i
  have a := double_cast m (3*(x i).val+1+shift (d i))
  have v : (fineSite x i).val=2*(x i).val+1 := by
    unfold fineSite
    refine ZMod.val_cast_of_lt ?_
    have := ZMod.val_lt (x i)
    change _ < (N:ℕ)*2; omega
  unfold cellSite
  refine Eq.trans ?_ a.symm
  simp only [centerSite]; rw [v]; exact cast_aux₃ _ _

/-- One ninth of the sum of the transports from `x` to the sites of its cell. -/
def cellTransport (U : GaugeField (N*3*2)) (x : Lattice N) (y : Lattice (N*3)) : Matrix (Fin 3) (Fin 3) ℂ :=
  ∑ d : Fin 4 → Fin 3, if y = cellSite x d then (1/9 : ℂ) • adjoint (transport U (centerSite (fineSite x)) (toCell 2 d)) else 0
/-- **The block average of the gluino**: one ninth of the sum of the 81 transported components of the cell. -/
def blockGluino (U : GaugeField (N*3*2)) : Matrix (Component N) (Component (N*3)) ℂ := of fun p q =>
  (1 : Matrix (Fin 4) (Fin 4) ℂ) p.2.1 q.2.1 * cellTransport U p.1 q.1 p.2.2 q.2.2
lemma spin_left {m : Type*} (S : Matrix (Fin 4) (Fin 4) ℂ) (M : Matrix (Component N) m ℂ) (x s a q) :
    ((onSpin S : FieldOp N) * M : Matrix (Component N) m ℂ) (x,s,a) q = ∑ u, S s u * M (x,u,a) q := by
  simp [Matrix.mul_apply,onSpin,Fintype.sum_prod_type,Matrix.one_apply]
lemma spin_right {m : Type*} (S : Matrix (Fin 4) (Fin 4) ℂ) (M : Matrix m (Component N) ℂ) (x s a q) :
    (M * (onSpin S : FieldOp N) : Matrix m (Component N) ℂ) q (x,s,a) = ∑ u, M q (x,u,a) * S u s := by
  simp [Matrix.mul_apply,onSpin,Fintype.sum_prod_type,Matrix.one_apply]
/-- The average commutes with spin matrices. -/
lemma blockGluino_spin (U : GaugeField (N*3*2)) (S : Matrix (Fin 4) (Fin 4) ℂ) :
    (onSpin S : FieldOp N) * blockGluino U = blockGluino U * (onSpin S : FieldOp (N*3)) := by
  ext ⟨x,s,a⟩ ⟨y,u,b⟩
  rw [spin_left,spin_right]
  simp [blockGluino,Matrix.one_apply,mul_comm]
lemma rotate_left {m : Type*} (t : Lattice N → SU2) (M : Matrix (Component N) m ℂ) (x s a q) :
    (rotate t * M : Matrix (Component N) m ℂ) (x,s,a) q = ∑ b, adjoint (t x) a b * M (x,s,b) q := by
  simp [Matrix.mul_apply,rotate,Fintype.sum_prod_type,Matrix.one_apply]
lemma rotate_right {m : Type*} (t : Lattice N → SU2) (M : Matrix m (Component N) ℂ) (x s a q) :
    (M * rotate t : Matrix m (Component N) ℂ) q (x,s,a) = ∑ b, M q (x,s,b) * adjoint (t x) b a := by
  simp [Matrix.mul_apply,rotate,Fintype.sum_prod_type,Matrix.one_apply]
lemma cell_gauge (t : Lattice (N*3*2) → SU2) (U : GaugeField (N*3*2)) (x : Lattice N) (y : Lattice (N*3)) :
    cellTransport (gaugeTransform t U) x y * adjoint (t (fineSite y)) = adjoint (t (centerSite (fineSite x))) * cellTransport U x y := by
  unfold cellTransport
  rw [Matrix.sum_mul,Matrix.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs with h
  · subst h
    rw [transport_gauge,arrive_site,Matrix.smul_mul,Matrix.mul_smul,← adjoint_mul,← adjoint_mul]
    congr 2; group
  · simp
/-- The block average of the gluino is gauge covariant. -/
theorem blockGluino_covariant (t : Lattice (N*3*2) → SU2) (U : GaugeField (N*3*2)) :
    blockGluino (gaugeTransform t U) * rotate (t ∘ fineSite) = rotate (t ∘ centerSite ∘ fineSite) * blockGluino U := by
  ext ⟨x,s,a⟩ ⟨y,u,b⟩
  rw [rotate_left,rotate_right]
  have h := congrFun (congrFun (cell_gauge t U x y) a) b
  simp only [Matrix.mul_apply] at h
  calc _ = (1 : Matrix (Fin 4) (Fin 4) ℂ) s u * ∑ c, cellTransport (gaugeTransform t U) x y a c * adjoint (t (fineSite y)) c b := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => mul_assoc _ _ _
    _ = _ := by
        rw [h,Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => mul_left_comm _ _ _
end
end Paper
