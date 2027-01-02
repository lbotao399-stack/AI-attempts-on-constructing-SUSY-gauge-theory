import Cutoff.Excursion

/-! # Disjoint fine links invisible to the overlap operator -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+}

/-- Move one step in each of two transverse directions. No plaquette
used in a target field contains the chosen link. -/
def base (x : Lattice N) : Lattice (N*2) := fineSite x + (unitStep 1 + unitStep 2)

lemma base_inj : Function.Injective (base (N:=N)) :=
  fun _ _ h => site_injective (add_right_cancel h)

lemma base_next (x y : Lattice N) (j : Fin 4) : base y + unitStep j ≠ base x := by
  unfold base
  rw [add_right_comm]
  exact fun h => site_odd x y j (add_right_cancel h)

lemma transverse (x y : Lattice N) (i : Fin 4) (hi : i = 1 ∨ i = 2) :
    fineSite y i ≠ base x i := by
  intro e
  have d : fineSite y i = fineSite x i + 1 := by
    rcases hi with rfl | rfl <;> simpa only [base,unitStep,Pi.add_apply,Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (1:Fin 4) ≠ 2),Pi.single_eq_of_ne (by decide : (2:Fin 4) ≠ 1),
      add_zero,zero_add] using e
  unfold fineSite at d
  have a := congrArg (ZMod.castHom (show 2 ∣ (N*2 : ℕ+).val from
    ⟨N.val,by simp [mul_comm]⟩) (ZMod 2)) d
  simp only [map_add,map_one,map_natCast] at a
  push_cast at a
  rw [show (2:ZMod 2) = 0 from rfl,zero_mul,zero_mul] at a
  exact absurd a (by decide)

lemma off_site (x y : Lattice N) : fineSite y ≠ base x :=
  fun e => transverse x y 1 (Or.inl rfl) (congrFun e 1)

lemma off_axis (x y : Lattice N) (j : Fin 4) : fineSite y + unitStep j ≠ base x := by
  intro e
  by_cases t : j = 1
  · apply transverse x y 2 (Or.inr rfl)
    simpa only [t,unitStep,Pi.add_apply,Pi.single_eq_of_ne (by decide : (2:Fin 4) ≠ 1),
      add_zero] using congrFun e 2
  apply transverse x y 1 (Or.inl rfl)
  simpa only [unitStep,Pi.add_apply,Pi.single_eq_of_ne (Ne.symm t),add_zero] using congrFun e 1

def kick (x : Lattice N) (g : SU2) : GaugeField (N*2) :=
  Function.update 1 (base x,0) g

lemma kick_off (x : Lattice N) (g : SU2) {z : Lattice (N*2)} {j : Fin 4}
    (a : (z,j) ≠ (base x,0)) : kick x g (z,j) = 1 := by
  rw [kick,Function.update_of_ne a,Pi.one_apply]

lemma kick_here (x : Lattice N) (g : SU2) : kick x g (base x,0) = g :=
  Function.update_self _ _ _

theorem links_fixed (x : Lattice N) (g : SU2) (U : GaugeField (N*2)) :
    fermionLinks (kick x g * U) = fermionLinks U := by
  funext ⟨y,i⟩
  have a : (fineSite y,i) ≠ (base x,0) :=
    fun h => off_site x y (congrArg Prod.fst h)
  have b : (fineSite y + unitStep i,i) ≠ (base x,0) := by
    intro e
    have p : i = 0 := congrArg Prod.snd e
    subst i
    exact off_axis x y 0 (congrArg Prod.fst e)
  simp only [fermionLinks,Pi.mul_apply,kick_off x g a,kick_off x g b,one_mul]

/-- The transformation commutes with integration at fixed fermion links. -/
lemma fill_kick (x : Lattice N) (g : SU2) (V : GaugeField N) (U : GaugeField (N*2)) :
    fill V (kick x g * U) = kick x g * fill V U := by
  funext ⟨z,i⟩
  by_cases h : ∃ y : Lattice N, fineSite y = z
  · obtain ⟨y,rfl⟩ := h
    have a : (fineSite y,i) ≠ (base x,0) :=
      fun e => off_site x y (congrArg Prod.fst e)
    simp only [fill,links_fixed,Pi.mul_apply,kick_off x g a,one_mul]
  rw [fill_outside _ _ _ _ h,Pi.mul_apply,Pi.mul_apply,fill_outside _ _ _ _ h]

end Paper.FermionFiber
end

/-! ## The fine plaquettes incident on a transverse link -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+}

open Finset

/-- Include the degenerate orientation for the count. It has Wilson factor one. -/
def incident (x : Lattice N) : Finset (Lattice (N*2) × Fin 4 × Fin 4) :=
  (univ.image fun j : Fin 4 => (base x, (0:Fin 4),j)) ∪
  (univ.image fun j : Fin 4 => (base x - unitStep j, (0:Fin 4),j))

lemma incident_card (x : Lattice N) : (incident x).card ≤ 8 := by
  refine (card_union_le _ _).trans ?_
  exact (Nat.add_le_add card_image_le card_image_le).trans (by simp)

lemma mem_incident (x : Lattice N) (z : Lattice (N*2)) (i j : Fin 4) :
    (z,i,j) ∈ incident x ↔ i = 0 ∧ (z = base x ∨ z + unitStep j = base x) := by
  simp only [incident,mem_union,mem_image,mem_univ,true_and,Prod.mk.injEq]
  constructor
  · rintro (⟨a,h,k,rfl⟩|⟨a,h,k,rfl⟩)
    · exact ⟨k.symm,Or.inl h.symm⟩
    · exact ⟨k.symm,Or.inr ((eq_sub_iff_add_eq).mp h.symm)⟩
  rintro ⟨rfl,h|h⟩
  · exact Or.inl ⟨j,h.symm,rfl,rfl⟩
  exact Or.inr ⟨j,(eq_sub_iff_add_eq.mpr h).symm,rfl,rfl⟩

lemma incident_separate {x y : Lattice N} (h : x ≠ y) :
    Disjoint (incident x) (incident y) := by
  rw [Finset.disjoint_left]
  rintro ⟨z,i,j⟩ a b
  rw [mem_incident] at a b
  rcases a.2 with s|s <;> rcases b.2 with t|t
  · exact h (base_inj (s.symm.trans t))
  · rw [s] at t
    exact base_next _ _ _ t
  · rw [t] at s
    exact base_next _ _ _ s
  exact h (base_inj (s.symm.trans t))

lemma away (x : Lattice N) (g : SU2) (U : GaugeField (N*2)) (z : Lattice (N*2))
    {i j : Fin 4} (ij : i < j) (h : (z,i,j) ∉ incident x) :
    plaquette (kick x g * U) z i j = plaquette U z i j := by
  rw [mem_incident] at h
  have a (w : Lattice (N*2)) : (w,j) ≠ (base x,0) :=
    fun e => (show (0:Fin 4) < j from (Fin.zero_le i).trans_lt ij).ne'
      (congrArg Prod.snd e)
  have b : (z,i) ≠ (base x,0) :=
    fun e => h ⟨congrArg Prod.snd e,Or.inl (congrArg Prod.fst e)⟩
  have d : (z + unitStep j,i) ≠ (base x,0) :=
    fun e => h ⟨congrArg Prod.snd e,Or.inr (congrArg Prod.fst e)⟩
  simp only [plaquette,Pi.mul_apply,kick_off x g b,kick_off x g d,kick_off x g (a _),one_mul]

lemma front (x : Lattice N) (g : SU2) (U : GaugeField (N*2)) {j : Fin 4} (h : 0 < j) :
    plaquette (kick x g * U) (base x) 0 j = g * plaquette U (base x) 0 j := by
  have a (w : Lattice (N*2)) : (w,j) ≠ (base x,0) := fun e => h.ne' (congrArg Prod.snd e)
  have b : (base x + unitStep j,(0:Fin 4)) ≠ (base x,0) :=
    fun e => base_next x x j (congrArg Prod.fst e)
  simp only [plaquette,Pi.mul_apply,kick_here,kick_off x g b,kick_off x g (a _),one_mul,mul_assoc]

lemma back (x : Lattice N) (g : SU2) (U : GaugeField (N*2)) (z : Lattice (N*2))
    {j : Fin 4} (h : 0 < j) (k : z + unitStep j = base x) :
    plaquette (kick x g * U) z 0 j = plaquette U z 0 j * (U (z,j) * g⁻¹ * (U (z,j))⁻¹) := by
  have a (w : Lattice (N*2)) : (w,j) ≠ (base x,0) := fun e => h.ne' (congrArg Prod.snd e)
  have b : (z,(0:Fin 4)) ≠ (base x,0) := by
    intro e
    have l : z = base x := congrArg Prod.fst e
    rw [l] at k
    exact base_next _ _ _ k
  simp only [plaquette,Pi.mul_apply,k,kick_here,kick_off x g b,kick_off x g (a _),one_mul]
  group

end Paper.FermionFiber
end

/-! ## An arbitrarily small loss in the Wilson action at every changed face -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+}

def factor (β : ℝ) (c : SU2 → ℝ) (U : SU2) :=
  Real.exp (β / 2 * (trace U.val).re) * c U

lemma size_square (U : SU2) : size U ^ 2 = 2 - (trace U.val).re := by
  rw [size_eq_chord,chord_square]

lemma near_one {c : SU2 → ℝ} (h : IsCutoff c) :
    ∃ d : ℝ, 0 < d ∧ ∀ U : SU2, size U ^ 2 < d → c 1 / 2 ≤ c U ∧ c U ≤ 2 * c 1 := by
  obtain ⟨k,l,a⟩ := h.smooth
  have b : k 2 = c 1 := by rw [a]; simp
  have p := h.one
  have q : {t | c 1 / 2 < k t ∧ k t < 2 * c 1} ∈ 𝓝 (2:ℝ) :=
    l.continuous.continuousAt.eventually (Ioo_mem_nhds (by rw [b]; linarith)
      (by rw [b]; linarith))
  obtain ⟨d,v,f⟩ := Metric.mem_nhds_iff.mp q
  refine ⟨d,v,fun U e => ?_⟩
  have s : (trace U.val).re ∈ Metric.ball (2:ℝ) d := by
    rw [Metric.mem_ball,dist_comm,Real.dist_eq,←size_square,abs_of_nonneg (sq_nonneg _)]
    exact e
  rw [a U]
  exact ⟨(f s).1.le,(f s).2.le⟩

lemma rotation {c : SU2 → ℝ} (h : IsCutoff c) {ε : ℝ} (e : 0 < ε) :
    ∃ (r : ℝ) (g : SU2), 0 < r ∧ 2 * r < size g ∧
      ∀ U V : SU2, size U ≤ r → size V ≤ r + size g → ∀ β : ℝ, 0 ≤ β →
        Real.exp (-β * ε) / 4 * factor β c U ≤ factor β c V := by
  obtain ⟨d,m,k⟩ := near_one h
  have z : size (arc 0 0) = 0 := by rw [arc_zero]; simp [size]
  have a : ∀ᶠ t in 𝓝 (0:ℝ), (2 * size (arc 0 t))^2 < min d ε :=
    ((continuous_const.mul arc_size).pow 2).continuousAt.eventually
      (gt_mem_nhds (by simp [z,m,e]))
  obtain ⟨δ,u,l⟩ := Metric.mem_nhds_iff.mp a
  obtain ⟨t,p,b⟩ := exists_between (lt_min u Real.pi_pos)
  have n : t ∈ Metric.ball (0:ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos p]
    exact (lt_min_iff.mp b).1
  have w := arc_size_pos p (lt_min_iff.mp b).2
  have y := lt_min_iff.mp (show (2 * size (arc 0 t))^2 < min d ε from l n)
  refine ⟨size (arc 0 t) / 3,arc 0 t,by linarith,by linarith,?_⟩
  intro U V s v β j
  have i : size U ^ 2 ≤ (2 * size (arc 0 t)) ^ 2 :=
    pow_le_pow_left₀ (show 0 ≤ size U from norm_nonneg _) (by linarith) _
  have o : size V ^ 2 ≤ (2 * size (arc 0 t)) ^ 2 :=
    pow_le_pow_left₀ (show 0 ≤ size V from norm_nonneg _) (by linarith) _
  have r : c U / 4 ≤ c V := by linarith [(k U (i.trans_lt y.1)).2,(k V (o.trans_lt y.1)).1]
  have q : -ε + (trace U.val).re / 2 ≤ (trace V.val).re / 2 := by
    linarith [size_square U,size_square V,sq_nonneg (size U),o.trans_lt y.2]
  unfold factor
  rw [show Real.exp (-β * ε) / 4 * (Real.exp (β / 2 * (trace U.val).re) * c U) =
      Real.exp (-β * ε + β / 2 * (trace U.val).re) * (c U / 4) by rw [Real.exp_add]; ring]
  exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left q j]))
    r (div_nonneg (h.nonneg _) (by norm_num)) (Real.exp_pos _).le

end Paper.FermionFiber
end

/-! ## Disjoint restrictions on the affected squares -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+}

def stars (s : Finset (Lattice N)) (r : ℝ) : Set (GaugeField (N*2)) :=
  {U | ∀ x ∈ s, ∀ z i j, i < j → (z,i,j) ∈ incident x → size (plaquette U z i j) ≤ r}

lemma stars_closed (s : Finset (Lattice N)) (r : ℝ) : IsClosed (stars s r) := by
  simp only [stars,Set.setOf_forall]
  refine isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_iInter fun z =>
    isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_le ?_ continuous_const
  exact ((continuous_subtype_val.comp (plaquette_continuous z i j)).sub continuous_const).norm

lemma retain {s : Finset (Lattice N)} {x : Lattice N} (a : x ∉ s) (g : SU2)
    {U : GaugeField (N*2)} {r : ℝ} (h : U ∈ stars (insert x s) r) :
    kick x g * U ∈ stars s r := by
  intro y p z i j ij t
  have k : (z,i,j) ∉ incident x :=
    Finset.disjoint_left.mp (incident_separate (show y ≠ x from fun l => a (l ▸ p))) t
  rw [away _ _ _ _ ij k]
  exact h y (Finset.mem_insert_of_mem p) z i j ij t

lemma leaves {s : Finset (Lattice N)} {x : Lattice N} {g : SU2}
    {U : GaugeField (N*2)} {r : ℝ} (b : 2 * r < size g) (h : U ∈ stars (insert x s) r) :
    kick x g * U ∉ stars (insert x s) r := by
  intro a
  have v : (base x,0,1) ∈ incident x :=
    (mem_incident ..).mpr ⟨rfl,Or.inl rfl⟩
  have p := h x (Finset.mem_insert_self ..) _ _ _ (by decide : (0:Fin 4)<1) v
  have q := a x (Finset.mem_insert_self ..) _ _ _ (by decide : (0:Fin 4)<1) v
  rw [front _ _ _ (by decide)] at q
  have u := size_mul (g * plaquette U (base x) 0 1) (plaquette U (base x) 0 1)⁻¹
  rw [mul_inv_cancel_right,size_inv] at u
  linarith

lemma changed (x : Lattice N) (g : SU2) (U : GaugeField (N*2)) (z : Lattice (N*2))
    {i j : Fin 4} (ij : i < j) (k : (z,i,j) ∈ incident x) :
    size (plaquette (kick x g * U) z i j) ≤ size (plaquette U z i j) + size g := by
  obtain ⟨rfl,a|a⟩ := (mem_incident ..).mp k
  · subst z
    rw [front _ _ _ ij,add_comm]
    exact size_mul _ _
  rw [back _ _ _ _ ij a]
  exact (size_mul _ _).trans_eq (by rw [size_conj,size_inv])

end Paper.FermionFiber
end

/-! ## Cost of rotating one link in the full fine Wilson product -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+}

open Finset

variable {c : SU2 → ℝ} {r q β : ℝ} {g : SU2}

lemma wilson_cost (h : IsCutoff c) (p : 0 ≤ q) (l : q ≤ 1)
    (b : ∀ U V : SU2, size U ≤ r → size V ≤ r + size g → q * factor β c U ≤ factor β c V)
    {x : Lattice N} {s : Finset (Lattice N)} {U : GaugeField (N*2)}
    (a : U ∈ stars (insert x s) r) :
    q ^ 8 * wilsonWeight β c U ≤ wilsonWeight β c (kick x g * U) := by
  have k : q ^ (incident x).card =
      ∏ z, if z ∈ incident x then q else 1 := by
    rw [prod_ite_mem _ _ (fun _ => q),univ_inter,prod_const]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one p l (incident_card x))
    ((wilsonFamily N β h).nonneg U)).trans ?_
  change q ^ (incident x).card * wilsonWeight β c U ≤ _
  rw [k,wilsonWeight,wilsonWeight,←prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro u _
    exact mul_nonneg (by split <;> first | exact p | exact zero_le_one)
      (by split <;> first | exact mul_nonneg (Real.exp_pos _).le (h.nonneg _) | exact zero_le_one)
  rintro ⟨z,i,j⟩ _
  dsimp only
  by_cases t : (z,i,j) ∈ incident x
  · rw [if_pos t]
    split
    · next ij =>
        have e := a x (mem_insert_self ..) _ _ _ ij t
        exact b _ _ e ((changed x g U z ij t).trans (add_le_add_left e _))
    simpa using l
  rw [if_neg t,one_mul]
  split
  · next ij => rw [away x g U z ij t]
  exact le_rfl

end Paper.FermionFiber
end

/-! ## A product bound for exclusions at disjoint links -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+}

variable {r w : ℝ} {g : SU2} {f : GaugeField (N*2) → ℝ}

lemma weaken {x : Lattice N} {s : Finset (Lattice N)} :
    stars (insert x s) r ⊆ stars s r :=
  fun _ h y p => h y (Finset.mem_insert_of_mem p)

variable (T : GaugeField (N*2) → GaugeField (N*2)) (ct : Continuous T)
  (eq : ∀ (x : Lattice N) (U : GaugeField (N*2)), T (kick x g * U) = kick x g * T U)

include ct eq in
lemma release_one (a : Integrable f (gaugeMeasure (N*2))) (p : ∀ U, 0 ≤ f U)
    (b : 2 * r < size g) (x : Lattice N) (s : Finset (Lattice N)) (d : x ∉ s)
    (v : ∀ U ∈ T ⁻¹' (stars (insert x s) r), w * f U ≤ f (kick x g * U)) :
    (1 + w) * (∫ U in T ⁻¹' (stars (insert x s) r), f U ∂gaugeMeasure (N*2)) ≤
      ∫ U in T ⁻¹' (stars s r), f U ∂gaugeMeasure (N*2) := by
  let A := T ⁻¹' (stars (insert x s) r)
  let B := T ⁻¹' (stars s r)
  have sub : A ⊆ B := Set.preimage_mono (weaken (x:=x) (s:=s) (r:=r))
  let k := kick x g
  have u : MeasurableSet A := (stars_closed (insert x s) r).measurableSet.preimage ct.measurable
  have l : MeasurableSet B := (stars_closed s r).measurableSet.preimage ct.measurable
  have e := left_shift k
  have z : MeasurableEmbedding (fun U => k * U) :=
    (MeasurableEquiv.mulLeft k).measurableEmbedding
  have m : Integrable (fun U => A.indicator f (k * U)) (gaugeMeasure (N*2)) :=
    e.integrable_comp_of_integrable (a.indicator u)
  have n : Integrable (fun U => B.indicator f (k * U)) (gaugeMeasure (N*2)) :=
    e.integrable_comp_of_integrable (a.indicator l)
  have h (U : GaugeField (N*2)) :
      A.indicator f (k * U) + w * A.indicator f U ≤ B.indicator f (k * U) := by
    by_cases c : U ∈ A
    · have h₁ : k * U ∉ A := by
        change T (kick x g * U) ∉ stars (insert x s) r
        rw [eq]
        exact leaves b c
      have h₂ : k * U ∈ B := by
        change T (kick x g * U) ∈ stars s r
        rw [eq]
        exact retain d g c
      rw [Set.indicator_of_mem c,Set.indicator_of_notMem h₁,
        Set.indicator_of_mem h₂,zero_add]
      exact v U c
    rw [Set.indicator_of_notMem c,mul_zero,add_zero]
    by_cases t : k * U ∈ A
    · rw [Set.indicator_of_mem t,Set.indicator_of_mem (sub t)]
    rw [Set.indicator_of_notMem t]
    exact Set.indicator_nonneg (fun _ _ => p _) _
  rw [←integral_indicator u,←integral_indicator l,add_mul,one_mul]
  calc
    _ = (∫ U, A.indicator f (k * U) + w * A.indicator f U ∂gaugeMeasure (N*2)) := by
      rw [integral_add m ((a.indicator u).const_mul w),integral_const_mul,
        e.integral_comp z (A.indicator f)]
    _ ≤ ∫ U, B.indicator f (k * U) ∂gaugeMeasure (N*2) :=
      integral_mono (m.add ((a.indicator u).const_mul w)) n h
    _ = _ := e.integral_comp z _

include ct eq in
theorem release (a : Integrable f (gaugeMeasure (N*2))) (p : ∀ U, 0 ≤ f U)
    (b : 2 * r < size g) (q : 0 ≤ w)
    (v : ∀ (x : Lattice N) (s : Finset (Lattice N)), ∀ U ∈ T ⁻¹' (stars (insert x s) r),
      w * f U ≤ f (kick x g * U)) (s : Finset (Lattice N)) :
    (1 + w) ^ s.card * (∫ U in T ⁻¹' (stars s r), f U ∂gaugeMeasure (N*2)) ≤
      ∫ U, f U ∂gaugeMeasure (N*2) := by
  induction s using Finset.induction_on with
  | empty =>
    have z : stars (N:=N) ∅ r = Set.univ := by ext; simp [stars]
    simp [z]
  | @insert x s d ih =>
    rw [Finset.card_insert_of_notMem d,pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (release_one T ct eq a p b x s d (v x s)) (by positivity)).trans ih

end Paper.FermionFiber
end

/-! ## Hard-cutoff mass under the unaltered smooth density -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+}

open YM.CF

/-- Exactly the condition in the first line of the flow's bare density,
on the fine links. -/
def hard (N : ℕ+) (t : ℝ) : Set (GaugeField (N*2)) :=
  {U | ∀ p, SU.group.chord (YM.Lattice.faceValue (fun e => toE (U e)) p) ≤ t}

lemma hard_iff (t : ℝ) (U : GaugeField (N*2)) :
    U ∈ hard N t ↔ ∀ z i j, i < j → size (plaquette U z i j) ≤ t :=
  all_faces U t

lemma hard_closed (N : ℕ+) (t : ℝ) : IsClosed (hard N t) := by
  have s : hard N t = {U : GaugeField (N*2) | ∀ z i j, i < j → size (plaquette U z i j) ≤ t} :=
    Set.ext (hard_iff t)
  rw [s]
  simp only [Set.setOf_forall]
  refine isClosed_iInter fun z => isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_iInter fun _ => isClosed_le ?_ continuous_const
  exact ((continuous_subtype_val.comp (plaquette_continuous z i j)).sub continuous_const).norm

theorem exclude_fixed {c : SU2 → ℝ} (h : IsCutoff c) {ε : ℝ} (e : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ (N : ℕ+) (β t : ℝ), 0 ≤ β → t ≤ r →
    ∀ T : GaugeField (N*2) → GaugeField (N*2), Continuous T →
    (∀ x g U, T (kick x g * U) = kick x g * T U) →
    ∀ F : GaugeField (N*2) → ℝ, (∀ x g U, F (kick x g * U) = F U) →
    (∀ U, Regular (fermionLinks U) → 0 ≤ F U) →
    Integrable (fun U => wilsonWeight β c (T U) * F (T U)) (gaugeMeasure (N*2)) →
      (1 + (Real.exp (-β * ε) / 4) ^ 8) ^ (N.val ^ 4) *
       (∫ U in T ⁻¹' (hard N t), wilsonWeight β c (T U) * F (T U)
          ∂gaugeMeasure (N*2)) ≤
        ∫ U, wilsonWeight β c (T U) * F (T U) ∂gaugeMeasure (N*2) := by
  obtain ⟨r,g,a,b,k⟩ := rotation h e
  refine ⟨r,a,?_⟩
  intro N β t p l T ct eq F fixed n i
  let f := fun U => wilsonWeight β c (T U) * F (T U)
  let q := Real.exp (-β * ε) / 4
  have q₀ : 0 ≤ q := by unfold q; positivity
  have q₁ : q ≤ 1 := by
    have d := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p) e.le)
    unfold q
    linarith
  have j (U) : 0 ≤ f U := by
    by_cases z : wilsonWeight β c (T U) = 0
    · simp [f,z]
    exact mul_nonneg ((wilsonFamily N β h).nonneg _) (n _ ((wilsonFamily N β h).regular _ z))
  have v (x : Lattice N) (s : Finset (Lattice N)) (U) (y : T U ∈ stars (insert x s) r) :
      q ^ 8 * f U ≤ f (kick x g * U) := by
    by_cases z : wilsonWeight β c (T U) = 0
    · simpa only [show f U = 0 from by simp [f,z],mul_zero] using j (kick x g * U)
    unfold f
    rw [eq,fixed,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (wilson_cost h q₀ q₁ (fun _ _ u w => k _ _ u w β p) y)
      (n _ ((wilsonFamily N β h).regular _ z))
  have z := release T ct (fun x => eq x g) i j b (pow_nonneg q₀ 8) v Finset.univ
  have d : (Finset.univ : Finset (Lattice N)).card = N.val ^ 4 := by
    simp [Lattice,ZMod.card]
  rw [d] at z
  apply le_trans _ z
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply setIntegral_mono_set i.integrableOn (ae_of_all _ j)
  apply ae_of_all
  intro U m _ _ y i j h _
  exact ((hard_iff _ _).mp m y i j h).trans l

theorem exclude {c : SU2 → ℝ} (h : IsCutoff c) {ε : ℝ} (e : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ (N : ℕ+) (β t : ℝ), 0 ≤ β → t ≤ r →
    ∀ T : GaugeField (N*2) → GaugeField (N*2), Continuous T →
    (∀ x g U, T (kick x g * U) = kick x g * T U) →
    ∀ F : GaugeField N → ℝ, (∀ V, Regular V → 0 ≤ F V) →
    Integrable (fun U => wilsonWeight β c (T U) * F (fermionLinks (T U))) (gaugeMeasure (N*2)) →
      (1 + (Real.exp (-β * ε) / 4) ^ 8) ^ (N.val ^ 4) *
       (∫ U in T ⁻¹' (hard N t), wilsonWeight β c (T U) * F (fermionLinks (T U))
          ∂gaugeMeasure (N*2)) ≤
        ∫ U, wilsonWeight β c (T U) * F (fermionLinks (T U)) ∂gaugeMeasure (N*2) := by
  obtain ⟨r,p,v⟩ := exclude_fixed h e
  refine ⟨r,p,?_⟩
  intro N β t b s T ct eq F n i
  exact v N β t b s T ct eq (fun U => F (fermionLinks U))
    (fun x g U => congrArg F (links_fixed x g U)) (fun U z => n _ z) i

end Paper.FermionFiber
end
