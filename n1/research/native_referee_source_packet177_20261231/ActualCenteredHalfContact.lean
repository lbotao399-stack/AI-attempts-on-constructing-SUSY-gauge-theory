import Paper.Bilinear

/-!
A contextual contact identity on the actual author auxiliary Gaussian,
not only the isolated bilinear. The contextual hypothesis is supplied
by disjoint actual sites in strict-half words.
-/
namespace Paper.ActualCenteredHalfContact
open Matrix Complex CliffordAlgebra
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

abbrev expr (C B : Matrix n n ℂ) (Y : Grass (n ⊕ n)) : ℂ :=
  berezinOn (gaussianOn (fromBlocks (-C) 0 0 B) * Y)

abbrev left (p : n) : Grass (n ⊕ n) := gen (Sum.inl p)
abbrev raw (p : n) : Grass (n ⊕ n) := gen (Sum.inr p)
def centered (p : n) : Grass (n ⊕ n) := left p + raw p

/-- The aux derivations that couple to this particular row annihilate
the whole spectator. It need not be a single monomial or homogeneous. -/
def Clean (C : Matrix n n ℂ) (q : n) (Y : Grass (n ⊕ n)) : Prop :=
  ∀ r, C q r ≠ 0 → deriv (Sum.inl r) Y = 0

theorem read_zero (C B : Matrix n n ℂ) : expr C B 0 = 0 := by
  simp [expr]

theorem read_add (C B : Matrix n n ℂ) (Y Z : Grass (n ⊕ n)) :
    expr C B (Y + Z) = expr C B Y + expr C B Z := by
  simp [expr,mul_add]

theorem last_aux_zero {C B : Matrix n n ℂ} (a : Cᵀ = -C)
    (s : C*C = -1) (q : n) (Y : Grass (n ⊕ n)) (hY : Clean C q Y) :
    expr C B (Y * left q) = 0 := by
  change berezinOn (gaussianOn (fromBlocks (-C) 0 0 B) * (Y * gen (Sum.inl q))) = 0
  rw [gaussian_parts (B:=B) a s]
  apply Finset.sum_eq_zero
  intro r _
  by_cases h : C q r = 0
  · simp [h]
  · simp [hY r h]

theorem last_aux_after_gen {C B : Matrix n n ℂ} (a : Cᵀ = -C)
    (s : C*C = -1) (q : n) (z : n ⊕ n) (Y : Grass (n ⊕ n))
    (hY : Clean C q Y) :
    expr C B (Y * gen z * left q) =
      ∑ r, C q r * expr C B (if Sum.inl r = z then Y else 0) := by
  change berezinOn (gaussianOn (fromBlocks (-C) 0 0 B) *
    ((Y * gen z) * gen (Sum.inl q))) = _
  rw [gaussian_parts (B:=B) a s]
  apply Finset.sum_congr rfl
  intro r _
  rw [deriv_gen]
  by_cases h : C q r = 0
  · simp [h]
  · rw [hY r h, zero_mul, sub_zero]
    rfl

theorem last_aux_pair {C B : Matrix n n ℂ} (a : Cᵀ = -C)
    (s : C*C = -1) (p q : n) (Y : Grass (n ⊕ n)) (hY : Clean C q Y) :
    expr C B (Y * left p * left q) = C q p * expr C B Y := by
  rw [last_aux_after_gen a s q (Sum.inl p) Y hY]
  rw [Finset.sum_eq_single p]
  · simp
  · intro r _ hr
    simp [hr,read_zero]
  · simp

theorem last_raw_aux {C B : Matrix n n ℂ} (a : Cᵀ = -C)
    (s : C*C = -1) (p q : n) (Y : Grass (n ⊕ n)) (hY : Clean C q Y) :
    expr C B (Y * raw p * left q) = 0 := by
  rw [last_aux_after_gen a s q (Sum.inr p) Y hY]
  simp [read_zero]

theorem last_aux_raw {C B : Matrix n n ℂ} (a : Cᵀ = -C)
    (s : C*C = -1) (p q : n) (Y : Grass (n ⊕ n)) (hY : Clean C p Y) :
    expr C B (Y * left p * raw q) = 0 := by
  have swap : left p * raw q = -(raw q * left p) := gen_swap (Sum.inl p) (Sum.inr q)
  rw [mul_assoc,swap,mul_neg]
  change berezinOn (gaussianOn (fromBlocks (-C) 0 0 B) * -(Y * (raw q * left p))) = 0
  rw [mul_neg,map_neg,← mul_assoc Y,show
    berezinOn (gaussianOn (fromBlocks (-C) 0 0 B) * (Y * raw q * left p)) = 0
      from last_raw_aux a s q p Y hY,neg_zero]

theorem centered_single_with_context {C B : Matrix n n ℂ} (a : Cᵀ = -C)
    (s : C*C = -1) (p : n) (Y : Grass (n ⊕ n)) (hY : Clean C p Y) :
    expr C B (Y * centered p) = expr C B (Y * raw p) := by
  rw [centered,mul_add,read_add,last_aux_zero a s p Y hY,zero_add]

theorem centered_pair_with_context {C B : Matrix n n ℂ} (a : Cᵀ = -C)
    (s : C*C = -1) (p q : n) (Y : Grass (n ⊕ n))
    (hp : Clean C p Y) (hq : Clean C q Y) :
    expr C B (Y * centered p * centered q) =
      expr C B (Y * raw p * raw q) + C q p * expr C B Y := by
  simp only [centered,mul_add,add_mul,read_add]
  rw [last_aux_pair a s p q Y hq,last_raw_aux a s p q Y hq,
    last_aux_raw a s p q Y hp]
  ring


/-- A spectator contains no given auxiliary slot iff setting that slot to
zero leaves it unchanged. This lets the actual no-read condition pass
through any finite product without requiring homogeneous parity. -/
theorem deriv_zero_iff_drop {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι) (Y : Grass ι) : deriv p Y = 0 ↔ subst (drop p) Y = Y := by
  rw [drop_spec]
  constructor
  · intro h
    rw [h,zero_mul,sub_zero]
  · intro h
    have he : deriv p Y * gen p = 0 := sub_eq_self.mp h
    have k := congrArg (deriv p) he
    rw [deriv_gen,if_pos rfl,map_zero] at k
    have z : deriv p (deriv p Y) = 0 :=
      CliffordAlgebra.contractRight_contractRight
        (Q:=(0:QuadraticForm ℂ (ι → ℂ))) (LinearMap.proj p) Y
    rwa [z,zero_mul,sub_zero] at k

theorem no_slot_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι) {Y Z : Grass ι} (hy : deriv p Y = 0) (hz : deriv p Z = 0) :
    deriv p (Y*Z) = 0 := by
  apply (deriv_zero_iff_drop p _).2
  rw [map_mul,(deriv_zero_iff_drop p Y).1 hy,(deriv_zero_iff_drop p Z).1 hz]

theorem no_slot_gen {ι : Type*} [Fintype ι] [DecidableEq ι] (p q : ι)
    (h : p ≠ q) : deriv p (gen q : Grass ι) = 0 := by
  have e := deriv_gen p q (1 : Grass ι)
  rwa [one_mul,if_neg h,deriv_one,zero_mul,sub_zero] at e

/-! Bind the contextual identity to actual Paper.Component and chargeConj,
not an arbitrary block-diagonal covariance. -/
variable {N : ℕ+}

/-- Spectator has no auxiliary generator at the actual mid gluino site. -/
def CleanSite (x : Lattice N) (Y : Grass (Component N ⊕ Component N)) : Prop :=
  ∀ r : Component N, r.1 = x → deriv (Sum.inl r) Y = 0


theorem cleanSite_mul (x : Lattice N) {Y Z : Grass (Component N ⊕ Component N)}
    (hy : CleanSite x Y) (hz : CleanSite x Z) : CleanSite x (Y*Z) := by
  intro r hr
  exact no_slot_mul (Sum.inl r) (hy r hr) (hz r hr)

theorem cleanSite_one (x : Lattice N) : CleanSite x (1 : Grass (Component N ⊕ Component N)) :=
  fun r _ => deriv_one (Sum.inl r)

theorem cleanSite_raw (x : Lattice N) (p : Component N) : CleanSite x (raw p) := by
  intro r _
  apply no_slot_gen
  simp

theorem cleanSite_centered_other (x : Lattice N) (p : Component N)
    (h : p.1 ≠ x) : CleanSite x (centered p) := by
  intro r hr
  rw [centered,map_add,no_slot_gen (Sum.inl r) (Sum.inr p) (by simp)]
  have hne : r ≠ p := fun e => h (e ▸ hr)
  rw [no_slot_gen (Sum.inl r) (Sum.inl p) (by simpa using hne),zero_add]

theorem cleanSite_row (x : Lattice N) (α : Fin 4) (i : Fin 3)
    (Y : Grass (Component N ⊕ Component N)) (h : CleanSite x Y) :
    Clean (onSpin chargeConj) (x,α,i) Y := by
  intro r hr
  apply h r
  by_contra hn
  apply hr
  simp [onSpin,hn,Ne.symm hn]

theorem actual_single_with_context (B : FieldOp N) (x : Lattice N)
    (α : Fin 4) (i : Fin 3) (Y : Grass (Component N ⊕ Component N)) (h : CleanSite x Y) :
    expr (onSpin chargeConj) B (Y * centered (x,α,i)) =
    expr (onSpin chargeConj) B (Y * raw (x,α,i)) := by
  exact centered_single_with_context charge_transpose field_square (x,α,i) Y (cleanSite_row x α i Y h)

theorem actual_pair_with_context (B : FieldOp N) (x : Lattice N)
    (α β : Fin 4) (i : Fin 3) (Y : Grass (Component N ⊕ Component N)) (h : CleanSite x Y) :
    expr (onSpin chargeConj) B (Y * centered (x,α,i) * centered (x,β,i)) =
    expr (onSpin chargeConj) B (Y * raw (x,α,i) * raw (x,β,i)) +
      chargeConj β α * expr (onSpin chargeConj) B Y := by
  have e := centered_pair_with_context (B:=B) charge_transpose field_square
    (x,α,i) (x,β,i) Y (cleanSite_row x α i Y h) (cleanSite_row x β i Y h)
  simpa [onSpin] using e

/-- Weighted actual target strength insertion: the fieldStrength row is
the literal one-face coefficient, with no clover substitution. -/
theorem actual_strength_with_context (B : FieldOp N) (U : GaugeField (N*2))
    (x : Lattice N) (ρ σ α : Fin 4) (Y : Grass (Component N ⊕ Component N))
    (h : CleanSite x Y) :
    expr (onSpin chargeConj) B
      (Y * ∑ i, fieldStrength U x ρ σ i • centered (x,α,i)) =
    expr (onSpin chargeConj) B
      (Y * ∑ i, fieldStrength U x ρ σ i • raw (x,α,i)) := by
  unfold expr
  simp only [Finset.mul_sum,mul_smul_comm,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [actual_single_with_context B x α i Y h]


/-- The genuine local coefficients of Paper.latticeField. -/
def coeff (u : Bool) : Matrix (Fin 4) (Fin 4) ℂ :=
  chargeConj * ((1/2:ℂ) • (1 + (if u then 1 else -1 : ℂ) • gammaFive))

def centeredBilinear (x : Lattice N) (u : Bool) : Grass (Component N ⊕ Component N) :=
  ∑ α, ∑ β, ∑ i : Fin 3, coeff u α β • (centered (x,α,i) * centered (x,β,i))

def rawBilinearMinusSix (x : Lattice N) (u : Bool) : Grass (Component N ⊕ Component N) :=
  (∑ α, ∑ β, ∑ i : Fin 3, coeff u α β • (raw (x,α,i) * raw (x,β,i))) - (6:ℂ) • 1

/-- The actual contextual reading is linear in its last insertion. -/
def reading (B : FieldOp N) (Y : Grass (Component N ⊕ Component N)) :
    Grass (Component N ⊕ Component N) →ₗ[ℂ] ℂ :=
  berezinOn.comp (LinearMap.mulLeft ℂ
    (gaussianOn (fromBlocks (-onSpin (N:=N) chargeConj) 0 0 B) * Y))

theorem reading_apply (B : FieldOp N) (Y Q : Grass (Component N ⊕ Component N)) :
    reading B Y Q = expr (onSpin chargeConj) B (Y * Q) := by
  unfold reading expr
  simp [LinearMap.comp_apply,LinearMap.mulLeft_apply, mul_assoc]

theorem actual_bilinear_with_context (B : FieldOp N) (x : Lattice N)
    (u : Bool) (Y : Grass (Component N ⊕ Component N)) (h : CleanSite x Y) :
    expr (onSpin chargeConj) B (Y * centeredBilinear x u) =
    expr (onSpin chargeConj) B (Y * rawBilinearMinusSix x u) := by
  let E := reading B Y
  rw [← reading_apply,← reading_apply]
  change E (centeredBilinear x u) = E (rawBilinearMinusSix x u)
  have eq (α β : Fin 4) (i : Fin 3) :
      E (centered (x,α,i) * centered (x,β,i)) =
      E (raw (x,α,i) * raw (x,β,i)) + chargeConj β α * E 1 := by
    simp only [E,reading_apply,mul_one,← mul_assoc]
    exact actual_pair_with_context B x α β i Y h
  simp only [centeredBilinear,rawBilinearMinusSix,map_sub,map_sum,map_smul,smul_eq_mul,
    eq,mul_add,Finset.sum_add_distrib]
  have hs : ∑ α, ∑ β, ∑ i : Fin 3,
      coeff u α β * (chargeConj β α * E 1) = -6 * E 1 := by
    have h6 : ∑ α, ∑ β, ∑ i : Fin 3, coeff u α β * chargeConj β α = -6 := six u
    calc
      _ = (∑ α, ∑ β, ∑ i : Fin 3, coeff u α β * chargeConj β α) * E 1 := by
        simp only [Finset.sum_mul,mul_assoc]
      _ = _ := by rw [h6]
  rw [hs]
  ring

/-- The last raw expression is exactly the author's literal microscopic
bilinear embedded in the second variables. -/
theorem rawBilinear_literal (U : GaugeField (N*2)) (x : Lattice N) (u : Bool) :
    rawBilinearMinusSix x u = subst second (latticeField x U (.bilinear u)) := by
  have sg : ∀ p : Component N, subst second (gluino p) = raw p := fun p => by
    change subst second (gen p) = gen (Sum.inr p)
    rw [subst_gen]
    simp [second,Matrix.one_apply]
  unfold rawBilinearMinusSix coeff latticeField
  simp only [map_sub,map_sum,map_smul,map_mul,sg,map_one]
  congr 1
  norm_num

end
end Paper.ActualCenteredHalfContact
#print axioms Paper.ActualCenteredHalfContact.actual_pair_with_context
#print axioms Paper.ActualCenteredHalfContact.actual_strength_with_context

#print axioms Paper.ActualCenteredHalfContact.actual_bilinear_with_context
#print axioms Paper.ActualCenteredHalfContact.rawBilinear_literal
