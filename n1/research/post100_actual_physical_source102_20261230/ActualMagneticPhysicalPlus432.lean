import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic


noncomputable section
open scoped BigOperators
namespace ActualMagneticAlias432

/-- The centered magnetic component is an odd half-shift.  This is
the literal integer mesh, including the centered alias representative. -/
theorem odd_mesh_distance (k : ℤ) (n M : ℝ) (hn : 0<n) (hM : 0<M) :
    Real.pi/(n*M) ≤ |Real.pi*(2*(k:ℝ)+1)/(n*M)| := by
  have hi : (1:ℤ) ≤ |2 * k+1| := by
    by_cases h : 0≤2*k+1
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos (by omega)]; omega
  have hr : (1:ℝ) ≤ |2 * (k:ℝ)+1| := by
    exact_mod_cast hi
  rw [abs_div,abs_of_pos (mul_pos hn hM),abs_mul,abs_of_pos Real.pi_pos]
  apply div_le_div_of_nonneg_right _ (mul_nonneg hn.le hM.le)
  nlinarith [mul_le_mul_of_nonneg_left hr Real.pi_pos.le]

/-- Centered alias q in [-π,π], one magnetic half-shift axis implies
the literal lattice momentum hat q has the requisite lower. -/
theorem hat_magnetic_floor (q n M : ℝ) (hn : 0<n) (hM : 0<M)
    (hq : |q| ≤Real.pi) (hshift : Real.pi/(n*M)≤ |q|) :
    2/(n*M) ≤ |2 * Real.sin (q/2)| := by
  have hhalf : |q/2| ≤Real.pi/2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right hq (by norm_num)
  have hs := Real.mul_abs_le_abs_sin hhalf
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hs
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have p := Real.pi_pos
  have hq' : (2/Real.pi)*(Real.pi/(n*M)) ≤ (2/Real.pi)*|q| :=
    mul_le_mul_of_nonneg_left hshift (by positivity)
  have he : (2/Real.pi)*(Real.pi/(n*M))=2/(n*M) := by
    field_simp
  rw [he] at hq'
  linarith

def hq (q : Fin 4→ℝ) (j : Fin 4) : ℝ := 2*Real.sin (q j/2)
def asq (q : Fin 4→ℝ) : ℝ := ∑ j, (hq q j)^2
def kWilson (q : Fin 4→ℝ) : ℝ := -1+(∑ j, (1-Real.cos (q j)))
def sSquare (q : Fin 4→ℝ) : ℝ := ∑ j, (Real.sin (q j))^2
def omegaWilson (q : Fin 4→ℝ) : ℝ := Real.sqrt ((kWilson q)^2+sSquare q)

theorem half_angle (q : ℝ) : 1-Real.cos q=(2*Real.sin (q/2))^2/2 := by
  have h := Real.cos_two_mul (q/2)
  rw [show 2*(q/2)=q by ring] at h
  nlinarith [h, Real.sin_sq_add_cos_sq (q/2)]

/-- Actual Wilson expression of Bands(2), not a freely assumed
positive alias denominator. -/
theorem wilson_omega_ge_one (q : Fin 4→ℝ) : 1≤omegaWilson q := by
  let a : Fin 4→ℝ := fun j=>1-Real.cos (q j)
  have ha : ∀ j, 0≤a j := fun j=>sub_nonneg.mpr (Real.cos_le_one _)
  have hsin : ∀ j, (Real.sin (q j))^2=2*a j-(a j)^2 := by
    intro j
    dsimp [a]
    nlinarith [Real.sin_sq_add_cos_sq (q j)]
  have he : 1≤(kWilson q)^2+sSquare q := by
    unfold kWilson sSquare
    change 1≤(-1+∑ j,a j)^2+∑ j,(Real.sin (q j))^2
    simp_rw [hsin]
    simp only [Fin.sum_univ_four]
    nlinarith [mul_nonneg (ha 0) (ha 1),mul_nonneg (ha 0) (ha 2),
      mul_nonneg (ha 0) (ha 3),mul_nonneg (ha 1) (ha 2),
      mul_nonneg (ha 1) (ha 3),mul_nonneg (ha 2) (ha 3)]
  unfold omegaWilson
  have hs := Real.sqrt_le_sqrt he
  simpa using hs

theorem wilson_den_floor (q : Fin 4→ℝ) :
    asq q/2≤omegaWilson q+kWilson q := by
  unfold kWilson asq hq
  have hsum : (∑ j:Fin 4,(2*Real.sin (q j/2))^2)/2 =
      ∑ j:Fin 4,(1-Real.cos (q j)) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun j _=> (half_angle (q j)).symm)
  rw [hsum]
  linarith [wilson_omega_ge_one q]

theorem sine_le_hat (q : ℝ) : |Real.sin q| ≤ |2 * Real.sin (q/2)| := by
  have he : Real.sin q = 2*Real.sin (q/2)*Real.cos (q/2) := by
    rw [← Real.sin_two_mul]
    congr 1
    ring
  rw [he,abs_mul]
  simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (q/2)) (abs_nonneg (2*Real.sin (q/2)))

/-- Pointwise actual alias summand. Only one color-shifted direction
is needed. Other components may be exactly zero. -/
theorem actual_alias_component (q : Fin 4→ℝ) (n M θ : ℝ)
    (hn : 0<n) (hM : 0<M) (hθ : 0≤θ) (hθM : θ*M≤2)
    (k : Fin 4) (hk : 2/(n*M)≤ |hq q k|) (j : Fin 4) :
    |θ * Real.sin (q j)/(omegaWilson q+kWilson q)| ≤2*n := by
  have hsk : (hq q k)^2≤asq q :=
    Finset.single_le_sum (fun i _=>sq_nonneg (hq q i)) (Finset.mem_univ k)
  have hsj : (hq q j)^2≤asq q :=
    Finset.single_le_sum (fun i _=>sq_nonneg (hq q i)) (Finset.mem_univ j)
  have hkp : 0 < |hq q k| := (by positivity : 0<2/(n*M)).trans_le hk
  have hS : 0<asq q := (sq_pos_of_pos hkp).trans_le (by simpa [sq_abs] using hsk)
  have hd : 0<omegaWilson q+kWilson q := (by positivity : 0<asq q/2).trans_le (wilson_den_floor q)
  have hjk : |hq q j| * |hq q k| ≤asq q := by
    have hh := sq_nonneg (|hq q j| - |hq q k|)
    rw [← sq_abs (hq q j)] at hsj
    rw [← sq_abs (hq q k)] at hsk
    nlinarith
  have hscale : θ≤(2*n)*(|hq q k|/2) := by
    have h₁ : θ≤2/M := (le_div_iff₀ hM).2 hθM
    have h₂ : (2/(n*M))*n≤ |hq q k| *n :=
      mul_le_mul_of_nonneg_right hk hn.le
    have he : (2/(n*M))*n=2/M := by field_simp
    rw [he] at h₂
    linarith
  have hs : |Real.sin (q j)| ≤ |hq q j| := sine_le_hat _
  rw [abs_div,abs_of_pos hd,abs_mul,abs_of_nonneg hθ]
  apply (div_le_iff₀ hd).2
  calc
    _≤θ*|hq q j|:=mul_le_mul_of_nonneg_left hs hθ
    _≤((2*n)*(|hq q k|/2))*|hq q j| :=
      mul_le_mul_of_nonneg_right hscale (abs_nonneg _)
    _=(2*n)/2*(|hq q j| * |hq q k|):=by ring
    _≤(2*n)/2*asq q:=mul_le_mul_of_nonneg_left hjk (by positivity)
    _=(2*n)*(asq q/2):=by ring
    _≤_:=mul_le_mul_of_nonneg_left (wilson_den_floor q) (by positivity)

/-- Original P holonomies on adjoint colors: Ω1 diag(1,-1,-1),
Ω2 diag(-1,1,-1), remaining two directions trivial. -/
def magneticShift (c : Fin 3) (j : Fin 4) : Bool :=
  decide ((j=0 ∧ c≠0) ∨ (j=1 ∧ c≠1))

theorem magnetic_has_shift (c : Fin 3) : ∃ j, magneticShift c j=true := by
  fin_cases c
  · exact ⟨1,by decide⟩
  · exact ⟨0,by decide⟩
  · exact ⟨0,by decide⟩

def actualMesh (n : ℝ) (c : Fin 3) (z : Fin 4→ℤ) (j : Fin 4) : ℝ :=
  Real.pi*(2*(z j:ℝ)+(if magneticShift c j then 1 else 0))/n

def actualAlias (n M : ℝ) (c : Fin 3) (z R : Fin 4→ℤ) (j : Fin 4) : ℝ :=
  (actualMesh n c z j+2*Real.pi*(R j:ℝ))/M

/-- For every actual alias integer shift, including one needed to
center the high momentum, the odd shifted axis is still odd. -/
theorem magnetic_alias_hat_floor (n M : ℕ) [NeZero n] [NeZero M]
    (c : Fin 3) (z R : Fin 4→ℤ)
    (hcenter : ∀ j, |actualAlias (n:ℝ) M c z R j| ≤Real.pi) :
    ∃ k, 2/((n:ℝ)*(M:ℝ))≤ |hq (actualAlias (n:ℝ) M c z R) k| := by
  obtain ⟨k,hk⟩ := magnetic_has_shift c
  refine ⟨k,?_⟩
  have hn : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hM : 0<(M:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have he : actualAlias (n:ℝ) M c z R k =
      Real.pi*(2*((z k+(n:ℤ)*R k:ℤ):ℝ)+1)/((n:ℝ)*(M:ℝ)) := by
    unfold actualAlias actualMesh
    simp only [hk,ite_true]
    push_cast
    field_simp
    ring
  exact hat_magnetic_floor _ _ _ hn hM (hcenter k) (by rw [he]; exact odd_mesh_distance _ _ _ hn hM)

/-- Actual normalized alias weights (Parseval proved in separate
geometric box lemma) yield a finite component estimate for the
literal full sum, not a principal alias. -/
theorem full_magnetic_alias_vector {I : Type*} [Fintype I]
    (n M : ℕ) [NeZero n] [NeZero M] (c : Fin 3) (z : Fin 4→ℤ)
    (R : I→Fin 4→ℤ) (w : I→ℝ) (θ : ℝ)
    (hθ : 0≤θ) (hθM : θ*(M:ℝ)≤2)
    (hw : ∀ i, 0≤w i) (hsum : (∑ i,w i)≤1)
    (hcenter : ∀ i j, |actualAlias (n:ℝ) M c z (R i) j| ≤Real.pi) :
    ∀ j, |∑ i,w i*
      (θ*Real.sin (actualAlias (n:ℝ) M c z (R i) j)/
      (omegaWilson (actualAlias (n:ℝ) M c z (R i))+kWilson (actualAlias (n:ℝ) M c z (R i))))|
      ≤2*(n:ℝ) := by
  intro j
  have hn : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hM : 0<(M:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  calc
    _≤∑ i,|w i*(θ*Real.sin (actualAlias (n:ℝ) M c z (R i) j)/
      (omegaWilson (actualAlias (n:ℝ) M c z (R i))+kWilson (actualAlias (n:ℝ) M c z (R i))))| :=
      Finset.abs_sum_le_sum_abs _ _
    _≤∑ i,w i*(2*(n:ℝ)) := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨k,hk⟩ := magnetic_alias_hat_floor n M c z (R i) (hcenter i)
      rw [abs_mul,abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left
        (actual_alias_component _ _ _ _ hn hM hθ hθM k hk j) (hw i)
    _=(∑ i,w i)*(2*(n:ℝ)) := by rw [Finset.sum_mul]
    _≤1*(2*(n:ℝ)) := mul_le_mul_of_nonneg_right hsum (by positivity)
    _=_:=by ring

/-- Uniform actual plus Gram reading.  The finite component route
loses only a fixed factor (17), independent of M, n. -/
theorem band_plus_compression_floor (n : ℕ) [NeZero n] (v : Fin 4→ℝ)
    (hv : ∀ j, |v j| ≤2*(n:ℝ)) :
    1/(17*(n:ℝ)^2)≤(1+∑ j,(v j)^2)⁻¹ := by
  have hn1 : 1≤(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hs : (∑ j,(v j)^2)≤16*(n:ℝ)^2 := by
    calc
      _≤∑ j:Fin 4,(2*(n:ℝ))^2 := by
        apply Finset.sum_le_sum
        intro j _
        have h := (sq_le_sq₀ (abs_nonneg (v j)) (by positivity : 0≤2*(n:ℝ))).2 (hv j)
        simpa [sq_abs] using h
      _=_:=by simp; ring
  have hd : 0<1+∑ j,(v j)^2 := by positivity
  rw [one_div]
  apply inv_anti₀ hd
  nlinarith

end ActualMagneticAlias432
#print axioms ActualMagneticAlias432.odd_mesh_distance
#print axioms ActualMagneticAlias432.hat_magnetic_floor
#print axioms ActualMagneticAlias432.half_angle
#print axioms ActualMagneticAlias432.wilson_omega_ge_one
#print axioms ActualMagneticAlias432.wilson_den_floor
#print axioms ActualMagneticAlias432.sine_le_hat
#print axioms ActualMagneticAlias432.actual_alias_component

#print axioms ActualMagneticAlias432.magnetic_has_shift
#print axioms ActualMagneticAlias432.magnetic_alias_hat_floor
#print axioms ActualMagneticAlias432.full_magnetic_alias_vector
#print axioms ActualMagneticAlias432.band_plus_compression_floor

noncomputable section
open scoped BigOperators ComplexConjugate
open Finset AddChar ZMod
namespace ActualBoxAliasParseval432
variable {M : ℕ} [NeZero M]

/-- Original centered box average has these exact probabilities with
the overall centered-cell phase omitted; modulus is unchanged. -/
def char (j : ZMod M) : ℂ := ZMod.stdAddChar j

theorem char_norm (j : ZMod M) : ‖char j‖=1 :=
  Circle.norm_coe _

theorem char_neg (j : ZMod M) : conj (char j)=char (-j) := by
  unfold char
  rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,
    AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

theorem char_add (i j : ZMod M) : char (i+j)=char i*char j :=
  AddChar.map_add_eq_mul _ _ _

theorem char_sum (t : ZMod M) :
    (∑ i:ZMod M,char (t*i)) = if t=0 then (M:ℂ) else 0 := by
  unfold char
  split_ifs with h
  · simp [h,ZMod.card]
  · exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar M h)

def spectralSum (f : ZMod M→ℂ) (r : ZMod M) : ℂ :=
  ∑ j, char (j*r)*f j

/-- Exact Parseval on actual finite cyclic character, not a guessed
alias weight normalization. -/
theorem parseval_actual (f : ZMod M→ℂ) :
    (∑ r:ZMod M, conj (spectralSum f r)*spectralSum f r) =
       (M:ℂ)*(∑ j:ZMod M,conj (f j)*f j) := by
  have he (r : ZMod M) : conj (spectralSum f r)*spectralSum f r =
      ∑ i:ZMod M,∑ j:ZMod M, (conj (f i)*f j)*char ((j-i)*r) := by
    unfold spectralSum
    rw [map_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul,char_neg,sub_mul,sub_eq_add_neg,char_add]
    ring
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Eq.trans _ (Finset.mul_sum _ _ _).symm
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, char_sum]
  simp [mul_comm,sub_eq_zero]
  
/-- The shifted one-dimensional physical box phases are unit modulus. -/
def shiftedPhase (p : ℝ) (j : ZMod M) : ℂ :=
  Complex.exp (Complex.I * ((p * (j.val:ℝ)/(M:ℝ) : ℝ):ℂ))

theorem shiftedPhase_norm (p : ℝ) (j : ZMod M) : ‖shiftedPhase p j‖=1 := by
  unfold shiftedPhase
  simp [Complex.norm_exp,Complex.mul_re]

def boxAlias (p : ℝ) (r : ZMod M) : ℂ :=
  (M:ℂ)⁻¹*spectralSum (shiftedPhase p) r

theorem box_alias_norm_le (p : ℝ) (r : ZMod M) : ‖boxAlias p r‖≤1 := by
  have hn : 0<(M:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hnorm : ‖spectralSum (shiftedPhase p) r‖≤(M:ℝ) := by
    unfold spectralSum
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul,char_norm,shiftedPhase_norm,Finset.sum_const,
      Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_one,le_refl]
  unfold boxAlias
  rw [norm_mul,norm_inv,Complex.norm_natCast]
  calc
    _≤(M:ℝ)⁻¹*(M:ℝ) := mul_le_mul_of_nonneg_left hnorm (by positivity)
    _=1:=inv_mul_cancel₀ hn.ne'

theorem box_alias_parseval (p : ℝ) :
    (∑ r:ZMod M,‖boxAlias p r‖^2)=1 := by
  have hn : 0<(M:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hpn := parseval_actual (shiftedPhase (M:=M) p)
  have he (j : ZMod M) : conj (shiftedPhase p j)*shiftedPhase p j=1 := by
    rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,shiftedPhase_norm]
    norm_num
  simp only [he,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_one] at hpn
  have hsum : (∑ r:ZMod M,‖spectralSum (shiftedPhase p) r‖^2)=(M:ℝ)^2 := by
    have hh : ((∑ r:ZMod M,‖spectralSum (shiftedPhase p) r‖^2 : ℝ):ℂ)=((M:ℝ)^2:ℝ) := by
      calc
        _ = ∑ r:ZMod M, ((Complex.normSq (spectralSum (shiftedPhase p) r)) : ℂ) := by
          simp only [Complex.normSq_eq_norm_sq,Complex.ofReal_sum]
        _ = _ := by
          simp only [Complex.normSq_eq_conj_mul_self]
          simpa [pow_two] using hpn
    exact_mod_cast hh
  unfold boxAlias
  simp_rw [norm_mul,norm_inv,Complex.norm_natCast,mul_pow,← Finset.mul_sum]
  rw [hsum]
  field_simp

/-- Actual four-dimensional tensor box, indexed by the four
cyclic alias directions, with each phase retained before squaring. -/
abbrev AliasIndex (M : ℕ) := ZMod M × ZMod M × ZMod M × ZMod M

def boxTensor (p : Fin 4→ℝ) (r : AliasIndex M) : ℂ :=
  boxAlias (p 0) r.1 * boxAlias (p 1) r.2.1 *
    boxAlias (p 2) r.2.2.1 * boxAlias (p 3) r.2.2.2

theorem box_tensor_parseval (p : Fin 4→ℝ) :
    (∑ r:AliasIndex M,‖boxTensor p r‖^2)=1 := by
  unfold AliasIndex boxTensor
  simp_rw [norm_mul,mul_pow,Fintype.sum_prod_type,
    ← Finset.mul_sum,box_alias_parseval,mul_one]
  simp_rw [← Finset.mul_sum,box_alias_parseval,mul_one]
  simp_rw [← Finset.mul_sum,box_alias_parseval,mul_one]
  exact box_alias_parseval _
  
theorem box_tensor_norm_le (p : Fin 4→ℝ) (r : AliasIndex M) :
    ‖boxTensor p r‖≤1 := by
  unfold boxTensor
  simp only [norm_mul]
  have h0 := box_alias_norm_le (p 0) r.1
  have h1 := box_alias_norm_le (p 1) r.2.1
  have h2 := box_alias_norm_le (p 2) r.2.2.1
  have h3 := box_alias_norm_le (p 3) r.2.2.2
  have h01 : ‖boxAlias (p 0) r.1‖*‖boxAlias (p 1) r.2.1‖≤1 := by
    simpa using mul_le_mul h0 h1 (norm_nonneg _) (by norm_num : (0:ℝ)≤1)
  have h012 : ‖boxAlias (p 0) r.1‖*‖boxAlias (p 1) r.2.1‖*‖boxAlias (p 2) r.2.2.1‖≤1 := by
    simpa using mul_le_mul h01 h2 (norm_nonneg _) (by norm_num : (0:ℝ)≤1)
  simpa using mul_le_mul h012 h3 (norm_nonneg _) (by norm_num : (0:ℝ)≤1)

/-- Both physical j=1 measured and j=4 smooth choices (indeed any
positive j), on the actual tensor alias weights. -/
theorem box_tensor_power_sum_le (p : Fin 4→ℝ) (j : ℕ) (hj : 1≤j) :
    (∑ r:AliasIndex M,‖boxTensor p r‖^(2*j))≤1 := by
  calc
    _ ≤ ∑ r:AliasIndex M,‖boxTensor p r‖^2 := by
      apply Finset.sum_le_sum
      intro r _
      apply pow_le_pow_of_le_one (norm_nonneg _) (box_tensor_norm_le p r)
      omega
    _=1:=box_tensor_parseval p

/-- The actual sampled alias q=(p+2πr)/M.  This is not just an
isometric unknown vector: its finite box geometric sum is literal. -/
theorem boxAlias_literal (p : ℝ) (r : ZMod M) :
    boxAlias p r=(M:ℂ)⁻¹ * ∑ j:ZMod M,
      Complex.exp (Complex.I * ((((p+2*Real.pi*(r.val:ℝ))/(M:ℝ))*(j.val:ℝ):ℝ):ℂ)) := by
  unfold boxAlias spectralSum shiftedPhase char
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hcast : (((j.val:ℤ)*(r.val:ℤ):ℤ):ZMod M)=j*r := by
    simp
  rw [← hcast,ZMod.stdAddChar_coe,← Complex.exp_add]
  congr 1
  push_cast
  ring

end ActualBoxAliasParseval432
#print axioms ActualBoxAliasParseval432.char_norm
#print axioms ActualBoxAliasParseval432.char_neg
#print axioms ActualBoxAliasParseval432.char_sum
#print axioms ActualBoxAliasParseval432.parseval_actual
#print axioms ActualBoxAliasParseval432.shiftedPhase_norm
#print axioms ActualBoxAliasParseval432.box_alias_norm_le
#print axioms ActualBoxAliasParseval432.box_alias_parseval

#print axioms ActualBoxAliasParseval432.box_tensor_parseval
#print axioms ActualBoxAliasParseval432.box_tensor_norm_le
#print axioms ActualBoxAliasParseval432.box_tensor_power_sum_le

#print axioms ActualBoxAliasParseval432.boxAlias_literal

namespace ActualMagneticPhysicalPlus432
open scoped BigOperators
open ActualMagneticAlias432 ActualBoxAliasParseval432
noncomputable section

def literalAliasIndex {M : ℕ} (r : AliasIndex M) : Fin 4→ℤ :=
  ![r.1.val,r.2.1.val,r.2.2.1.val,r.2.2.2.val]

def centeredAliasIndex {M : ℕ} (r : AliasIndex M) (center : Fin 4→ℤ) : Fin 4→ℤ :=
  fun j => literalAliasIndex r j+(M:ℤ)*center j

/-- Literal original alias sum with the mesh-dependent physical
tensor box and centered high-momentum integer representatives.
j=1 or4, θ from actual Bands table. -/
def physicalVector (n M : ℕ) [NeZero n] [NeZero M]
    (c : Fin 3) (z : Fin 4→ℤ) (center : AliasIndex M→Fin 4→ℤ)
    (j : ℕ) (θ : ℝ) (mu : Fin 4) : ℝ :=
  ∑ r:AliasIndex M, ‖boxTensor (actualMesh (n:ℝ) c z) r‖^(2*j) *
    (θ*Real.sin (actualAlias (n:ℝ) M c z (centeredAliasIndex r (center r)) mu) /
      (omegaWilson (actualAlias (n:ℝ) M c z (centeredAliasIndex r (center r))) +
       kWilson (actualAlias (n:ℝ) M c z (centeredAliasIndex r (center r)))))

/-- Direct actual physical scalar plus gap, no alias weight
or Wilson denominator floor assumed. Center is the true
integer choice of the original centered aliases. -/
theorem physical_plus_floor (n M : ℕ) [NeZero n] [NeZero M]
    (c : Fin 3) (z : Fin 4→ℤ) (center : AliasIndex M→Fin 4→ℤ)
    (j : ℕ) (θ : ℝ) (hj : 1≤j) (hθ : 0≤θ) (hθM : θ*(M:ℝ)≤2)
    (hcenter : ∀ r mu, |actualAlias (n:ℝ) M c z (centeredAliasIndex r (center r)) mu|≤Real.pi) :
    1/(17*(n:ℝ)^2)≤(1+∑ mu,(physicalVector n M c z center j θ mu)^2)⁻¹ := by
  apply band_plus_compression_floor n
  intro mu
  unfold physicalVector
  exact full_magnetic_alias_vector n M c z
    (fun r=>centeredAliasIndex r (center r))
    (fun r=>‖boxTensor (actualMesh (n:ℝ) c z) r‖^(2*j))
    θ hθ hθM (fun r=>pow_nonneg (norm_nonneg _) _)
    (box_tensor_power_sum_le (actualMesh (n:ℝ) c z) j hj) hcenter mu

/-- Smooth comparison value θ=1/M and j=4, literal original chosen
terminal coordinate. -/
theorem smooth_physical_plus_floor (n M : ℕ) [NeZero n] [NeZero M]
    (c : Fin 3) (z : Fin 4→ℤ) (center : AliasIndex M→Fin 4→ℤ)
    (hcenter : ∀ r mu, |actualAlias (n:ℝ) M c z (centeredAliasIndex r (center r)) mu|≤Real.pi) :
    1/(17*(n:ℝ)^2)≤
      (1+∑ mu,(physicalVector n M c z center 4 (1/(M:ℝ)) mu)^2)⁻¹ := by
  have hM : 0<(M:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  apply physical_plus_floor n M c z center 4 (1/(M:ℝ)) (by decide) (by positivity) _ hcenter
  calc
    _ = 1 := div_mul_cancel₀ _ hM.ne'
    _ ≤ 2 := by norm_num

end
end ActualMagneticPhysicalPlus432
#print axioms ActualMagneticPhysicalPlus432.physical_plus_floor
#print axioms ActualMagneticPhysicalPlus432.smooth_physical_plus_floor

