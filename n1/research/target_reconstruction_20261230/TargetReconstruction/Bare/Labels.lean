import TargetReconstruction.Bare.Nodes

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap ComplexConjugate
noncomputable section

namespace BareLabels

abbrev Mat := Matrix (Fin 4) (Fin 4) ℤ

/-- Entries on the coordinate vectors, before inserting the time factors. -/
def entry (A B : SL2) (M : Mat) : Field → Field → ℂ
  | .bilinear u, .bilinear v => if u = v then 1 else 0
  | .strength ρ σ α, .strength μ ν β => (M μ ρ : ℂ) * M ν σ * spin A B α β
  | _, _ => 0

lemma turn_single (A B : SL2) (M : Mat) (l m : Field) :
    labelTurn A B M (Pi.single l 1) m = entry A B M l m := by
  rw [labelTurn, Fintype.linearCombination_apply, Fintype.sum_eq_single l
    (fun k hk => by simp [hk]), Pi.single_eq_same, one_smul]
  have s : liftSpin A B = spin A B := rfl
  cases l <;> cases m <;>
    simp [entry, Pi.single_apply, Finset.sum_apply, s, ite_and, eq_comm]

lemma adj_single (l m : Field) :
    labelAdjoint (Pi.single l 1) m =
      (match l with
        | .bilinear _ => (1 : ℂ)
        | .strength ρ σ _ => (flipMatrix ρ ρ : ℂ) * flipMatrix σ σ) * conjugation l m := by
  rw [labelAdjoint, Fintype.sum_eq_single l (fun k hk => by simp [hk]),
    Pi.single_eq_same, map_one, one_smul]
  rcases l with u | ⟨ρ,σ,α⟩ <;> rcases m with v | ⟨μ,ν,β⟩
  · cases u <;> cases v <;> simp [conjugation]
  · simp [conjugation]
  · simp [conjugation, Finset.sum_apply]
  · by_cases a : ρ = μ <;> by_cases b : σ = ν <;>
      simp [Pi.single_apply, conjugation, Finset.sum_apply, a, b, eq_comm]

def adj : (Field → ℂ) →ₛₗ[starRingEnd ℂ] (Field → ℂ) where
  toFun := labelAdjoint
  map_add' := by
    intro v w
    simp [labelAdjoint, add_smul, Finset.sum_add_distrib]
  map_smul' := by
    intro z v
    simp [labelAdjoint, mul_smul, Finset.smul_sum]

lemma basis_sum (u : Field → ℂ) : u = ∑ l, u l • (Pi.single l 1 : Field → ℂ) :=
  label_sum LinearMap.id u

lemma turn_mul (A B A' B' : SL2) (M M' : Mat) :
    labelTurn (A * A') (B * B') (M * M') = labelTurn A B M ∘ₗ labelTurn A' B' M' := by
  apply LinearMap.ext
  intro u
  rw [label_sum _ u, label_sum (_ ∘ₗ _) u]
  refine Finset.sum_congr rfl fun l _ => congrArg (u l • ·) ?_
  rw [LinearMap.comp_apply, label_sum (labelTurn A B M)]
  funext m
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, turn_single, field_sum]
  cases l <;> cases m
  · simp [entry]
  · simp [entry]
  · simp [entry]
  · simp only [entry, zero_mul, Finset.sum_const_zero, zero_add, spin_mul, Matrix.mul_apply]
    push_cast
    rw [← sum_three]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring

lemma adj_entry (l m : Field) :
    adj (Pi.single l 1) m =
      (match l with
        | .bilinear _ => (1 : ℂ)
        | .strength ρ σ _ => (flipMatrix ρ ρ : ℂ) * flipMatrix σ σ) * conjugation l m :=
  adj_single l m

lemma turn_one : labelTurn 1 1 1 = LinearMap.id := by
  apply LinearMap.ext
  intro u
  rw [label_sum _ u, label_sum LinearMap.id u]
  refine Finset.sum_congr rfl fun l _ => congrArg (u l • ·) ?_
  funext m
  rw [turn_single, LinearMap.id_apply]
  rcases l with r | ⟨ρ,σ,α⟩ <;> rcases m with t | ⟨μ,ν,β⟩
  · simp [entry, Pi.single_apply, eq_comm]
  · simp [entry]
  · simp [entry]
  · by_cases a : ρ = μ <;> by_cases b : σ = ν <;> by_cases c : α = β <;>
      simp [entry, spin_one, Matrix.one_apply, a, b, c, eq_comm]

open Classical in
lemma turn_parity (l : Field) : labelTurn (-1) (-1) 1 (Pi.single l 1) =
    (if l.fermionic then -1 else 1 : ℂ) • Pi.single l 1 := by
  funext m
  rw [turn_single, Pi.smul_apply, smul_eq_mul]
  have s : spin (-1) (-1) = -1 := (spin_conj isConj_neg_one).trans spinor_neg_one
  rcases l with r | ⟨ρ,σ,α⟩ <;> rcases m with t | ⟨μ,ν,β⟩
  · simp [entry, Field.fermionic, Pi.single_apply, eq_comm]
  · simp [entry]
  · simp [entry]
  · by_cases a : ρ = μ <;> by_cases b : σ = ν <;> by_cases c : α = β <;>
      simp [entry, Field.fermionic, s, Matrix.one_apply, a, b, c, eq_comm]

end BareLabels

open BareLabels

theorem symmetricStable : SymmetricStable := by
  constructor
  · intro A B M u hu
    rw [label_sum _ u]
    constructor
    · intro r
      simp [field_sum, Finset.sum_apply, turn_single, entry, hu.1]
    · intro ρ σ α
      simp only [field_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, turn_single,
        entry, mul_zero, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => ?_
      rw [hu.2 j i k]
      ring
  · intro u hu
    change adj u ∈ symmetricLabels
    rw [basis_sum u, map_sum]
    constructor
    · intro r
      simp [field_sum, map_smulₛₗ, Finset.sum_apply, adj_entry, conjugation, hu.1]
    · intro ρ σ α
      simp only [field_sum, map_smulₛₗ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        adj_entry, conjugation, mul_zero, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => ?_
      simp only [hu.2 j i k, and_comm]
      ring

namespace BareLabels

def time (k : Fin 4) : ℂ := if k = 3 then -I else 1

lemma time_lor {A B : SL2} {M : Mat} (h : Turns A B (M.map Int.cast)) (ρ μ : Fin 4) :
    time ρ * lor A B μ ρ = (M μ ρ : ℂ) * time μ := by
  have e := Cone.Turn.wt_rot A B (fun y => WithLp.toLp 2 (M.map Int.cast *ᵥ y.ofLp)) h μ ρ
  have a : (Cone.axis ρ).ofLp = Pi.single ρ (1 : ℝ) := by
    ext i
    simp [Cone.axis, PiLp.single_apply, Pi.single_apply]
  simp only [a, Matrix.mulVec_single_one, Matrix.col_apply,
    Matrix.map_apply, Complex.ofReal_intCast] at e
  have t (k : Fin 4) : Cone.Turn.wt k * time k = -I := by
    unfold Cone.Turn.wt time
    split <;> simp
  apply mul_left_cancel₀ (neg_ne_zero.mpr I_ne_zero)
  calc
    _ = (Cone.Turn.wt μ * lor A B μ ρ) * (time ρ * time μ) := by rw [← t μ]; ring
    _ = _ := by rw [← e, ← t ρ]; ring

lemma timed_single (l : Field) :
    timed LinearMap.id (Pi.single l 1) = timeFactor l • Pi.single l 1 := by
  ext m
  change timeFactor m * (Pi.single l 1 : Field → ℂ) m = _
  by_cases h : m = l <;> simp [h]

lemma time_flip (k : Fin 4) : time k * (flipMatrix k k : ℂ) = conj (time k) := by
  by_cases h : k = 3 <;> simp [time, flipMatrix, h]

end BareLabels

theorem labelsAgree : LabelsAgree := by
  intro o ho
  constructor
  · intro A B M _ ht u
    rw [basis_sum u]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun l _ => congrArg (u l • ·) ?_
    rw [timed_single, map_smul, Flux.Algebra.rot_target ho]
    funext m
    change timeFactor m * labelTurn A B M (Pi.single l 1) m =
      timeFactor l * (Pi.single l 1 ᵥ* coeff A B) m
    rw [turn_single, single_one_vecMul]
    rcases l with r | ⟨ρ,σ,α⟩ <;> rcases m with t | ⟨μ,ν,β⟩
    · simp [entry, coeff, timeFactor]
    · simp [entry, coeff]
    · simp [entry, coeff]
    · change time μ * time ν * ((M μ ρ : ℂ) * M ν σ * spin A B α β) =
        time ρ * time σ * (lor A B μ ρ * lor A B ν σ * spin A B α β)
      calc
        _ = (time ρ * lor A B μ ρ) * (time σ * lor A B ν σ) * spin A B α β := by
          rw [time_lor ht, time_lor ht]
          ring
        _ = _ := by ring
  · intro u
    change timed LinearMap.id (adj u) = _
    rw [basis_sum u]
    simp only [map_sum, map_smul, map_smulₛₗ]
    refine Finset.sum_congr rfl fun l _ => congrArg (conj (u l) • ·) ?_
    rw [timed_single, map_smulₛₗ, ho.star]
    funext m
    change timeFactor m * adj (Pi.single l 1) m = conj (timeFactor l) * conjugation l m
    rw [adj_entry]
    rcases l with r | ⟨ρ,σ,α⟩ <;> rcases m with t | ⟨μ,ν,β⟩
    · simp [timeFactor]
    · simp [conjugation]
    · simp [conjugation]
    · simp only [conjugation]
      split
      · next h =>
          obtain ⟨rfl, rfl⟩ := h
          change time ρ * time σ * _ = conj (time ρ * time σ) * _
          rw [map_mul, ← time_flip, ← time_flip]
          ring
      · simp

namespace BareLabels

/-- The spinor coefficient of the adjoint. -/
def J (α β : Fin 4) : ℂ := -(chargeConj * gamma 3) β α

lemma J_matrix : J = !![0,0,0,-1; 0,0,1,0; 0,1,0,0; -1,0,0,0] := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [J, Matrix.mul_apply, Fin.sum_univ_four, chargeConj, gamma]

lemma spin_matrix (A B : SL2) :
    spin A B = !![A.val 1 1, -A.val 0 1, 0, 0; -A.val 1 0, A.val 0 0, 0, 0;
                  0, 0, B.val 0 0, B.val 1 0; 0, 0, B.val 0 1, B.val 1 1] := by
  unfold spin
  have inv : (A⁻¹).val = adjugate A.val := Matrix.SpecialLinearGroup.coe_inv A
  rw [inv, adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma J_square (α β : Fin 4) :
    ∑ k, conj (J α k) * J k β = if β = α then 1 else 0 := by
  rw [J_matrix]
  fin_cases α <;> fin_cases β <;> simp [Fin.sum_univ_four]

lemma J_spin {A B A' B' : SL2} (h : IsConj B A') (h' : IsConj A B') (α β : Fin 4) :
    ∑ k, conj (spin A B α k) * J k β = ∑ k, J α k * spin A' B' k β := by
  unfold IsConj at h h'
  rw [J_matrix, spin_matrix, spin_matrix, h, h']
  fin_cases α <;> fin_cases β <;> simp [Fin.sum_univ_four]

def sign (i : Fin 4) : ℂ := flipMatrix i i

lemma sign_sq (i : Fin 4) : sign i * sign i = 1 := by
  by_cases h : i = 3 <;> simp [sign, flipMatrix, h]

lemma sign_conj (i : Fin 4) : conj (sign i) = sign i := by simp [sign]

lemma flip_entry (M : Mat) (i j : Fin 4) :
    ((flipMatrix * M * flipMatrix) i j : ℂ) = sign i * M i j * sign j := by
  simp [sign, flipMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal]

lemma adj_bilinear (u : Field → ℂ) (r : Bool) :
    adj u (.bilinear r) = conj (u (.bilinear !r)) := by
  conv_lhs => rw [basis_sum u]
  cases r <;> simp [field_sum, map_smulₛₗ, Finset.sum_apply, adj_entry, conjugation]

lemma adj_strength (u : Field → ℂ) (ρ σ β : Fin 4) :
    adj u (.strength ρ σ β) = ∑ α, conj (u (.strength ρ σ α)) *
      (sign ρ * sign σ * J α β) := by
  conv_lhs => rw [basis_sum u]
  simp [field_sum, map_smulₛₗ, Finset.sum_apply, adj_entry, conjugation,
    ite_and, mul_ite, sign, J]

lemma adj_strength_single (ρ σ α : Fin 4) :
    adj (Pi.single (.strength ρ σ α) 1) =
      ∑ k, (sign ρ * sign σ * J α k) • (Pi.single (.strength ρ σ k) 1 : Field → ℂ) := by
  change labelAdjoint _ = _
  rw [labelAdjoint, Fintype.sum_eq_single (.strength ρ σ α) (fun k hk => by simp [hk]),
    Pi.single_eq_same, map_one, one_smul]
  simp [sign, J]

lemma adj_involutive (u : Field → ℂ) : adj (adj u) = u := by
  funext m
  rcases m with r | ⟨ρ,σ,β⟩
  · simp [adj_bilinear]
  · simp only [adj_strength, map_sum, map_mul, sign_conj, starRingEnd_self_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      _ = ∑ α, u (.strength ρ σ α) * ∑ k, conj (J α k) * J k β := by
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        calc
          _ = sign ρ * sign ρ * (sign σ * sign σ) *
              (u (.strength ρ σ α) * (conj (J α k) * J k β)) := by ring
          _ = _ := by rw [sign_sq, sign_sq, one_mul, one_mul]
      _ = _ := by simp [J_square]

lemma adj_bilinear_single (r : Bool) :
    adj (Pi.single (.bilinear r) 1) = Pi.single (.bilinear !r) 1 := by
  change labelAdjoint _ = _
  rw [labelAdjoint, Fintype.sum_eq_single (.bilinear r) (fun k hk => by simp [hk]),
    Pi.single_eq_same, map_one, one_smul]

lemma turn_bilinear (A B : SL2) (M : Mat) (r : Bool) :
    labelTurn A B M (Pi.single (.bilinear r) 1) = Pi.single (.bilinear r) 1 := by
  rw [labelTurn, Fintype.linearCombination_apply, Fintype.sum_eq_single (.bilinear r)
    (fun k hk => by simp [hk]), Pi.single_eq_same, one_smul]

lemma adj_turn_single {A B A' B' : SL2} (h : IsConj B A') (h' : IsConj A B')
    (M : Mat) (l : Field) :
    adj (labelTurn A B M (Pi.single l 1)) =
      labelTurn A' B' (flipMatrix * M * flipMatrix) (adj (Pi.single l 1)) := by
  rcases l with r | ⟨ρ,σ,α⟩
  · rw [turn_bilinear, adj_bilinear_single, turn_bilinear]
  rw [adj_strength_single, map_sum]
  funext m
  rcases m with r | ⟨μ,ν,β⟩
  · simp [adj_bilinear, Finset.sum_apply, turn_single, entry]
  simp only [adj_strength, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul,
    turn_single, entry, map_mul, map_intCast, flip_entry]
  let c := (M μ ρ : ℂ) * M ν σ * (sign μ * sign ν)
  calc
    _ = c * ∑ k, conj (spin A B α k) * J k β := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by unfold c; ring
    _ = _ := by
      rw [J_spin h h', Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      symm
      calc
        _ = (sign ρ * sign ρ) * (sign σ * sign σ) *
            (c * (J α k * spin A' B' k β)) := by unfold c; ring
        _ = _ := by rw [sign_sq, sign_sq, one_mul, one_mul]

end BareLabels

theorem labelGroup : LabelGroup := by
  refine ⟨turn_one, turn_mul, turn_parity, map_add adj, map_smulₛₗ adj, adj_involutive, ?_⟩
  intro A B A' B' M _ h h' _ u
  change adj (labelTurn A B M u) = labelTurn A' B' _ (adj u)
  rw [basis_sum u]
  simp only [map_sum, map_smul, map_smulₛₗ, adj_turn_single h h']

end
end TargetReconstruction
