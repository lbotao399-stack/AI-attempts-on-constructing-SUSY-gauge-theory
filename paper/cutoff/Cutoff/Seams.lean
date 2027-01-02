import Paper.Index
import YM.CF.Lattice.Anti
import Paper.Step03

/-! # Moving all four antiperiodic seams to the last links -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Lat YM.CF.Index.Section
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker

open Finset
variable {N : ℕ+}

def sideSign (k x : ZMod N.val) : ℂ := if x.val ≤ k.val then 1 else -1

lemma wrap : (-1 : ZMod N.val).val + 1 = N.val := by
  rcases N with ⟨n,h⟩
  cases n with
  | zero => cases h
  | succ n => exact congrArg (·+1) (ZMod.val_neg_one n)

lemma side_step (k x : ZMod N.val) :
    (if x = -1 then (-1:ℂ) else 1) * sideSign (N:=N) k (x+1) =
      sideSign (N:=N) k x * (if x = k then -1 else 1) := by
  have v := ZMod.val_lt k
  have u := ZMod.val_lt x
  have e := wrap (N:=N)
  have w := (ZMod.val_injective N.val).eq_iff (a:=x) (b:=k)
  have r := (ZMod.val_injective N.val).eq_iff (a:=x) (b:=-1)
  simp only [← w]
  by_cases m : x = -1
  · have z := r.mpr m
    rw [if_pos m,show x+1 = 0 by rw [m,neg_add_cancel],sideSign,sideSign,ZMod.val_zero,
      if_pos (Nat.zero_le _)]
    split_ifs <;> first | ring1 | omega
  have z := mt r.mp m
  have a : (x+1).val = x.val+1 := by
    have j : x.val+1 < N.val := by omega
    simpa only [Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val] using ZMod.val_natCast_of_lt j
  rw [if_neg m,sideSign,sideSign,a]
  split_ifs <;> first | ring1 | omega

def signs (k x : Lattice N) : ℂ := ∏ i, sideSign (N:=N) (k i) (x i)

lemma one_step (k x : Lattice N) (i : Fin 4) :
    seam (anticut N) x i * signs k (x+unitStep i) = signs k x * seam k x i := by
  have z : ∏ j ∈ univ.erase i, sideSign (N:=N) (k j) ((x+unitStep i : Lattice N) j) =
      ∏ j ∈ univ.erase i, sideSign (N:=N) (k j) (x j) := by
    refine prod_congr rfl fun j u => ?_
    simp [unitStep,(mem_erase.mp u).1]
  unfold signs
  rw [← mul_prod_erase _ _ (mem_univ i),z,
    ← mul_prod_erase _ (fun j => sideSign (N:=N) (k j) (x j)) (mem_univ i)]
  simp only [seam,anticut,Pi.add_apply,unitStep,Pi.single_eq_same,← mul_assoc]
  exact (congrArg (· * _) (side_step (N:=N) (k i) (x i))).trans (mul_right_comm ..)

lemma signs_sq (k x : Lattice N) : signs k x * signs k x = 1 := by
  rw [signs,← prod_mul_distrib]
  exact prod_eq_one fun _ _ => by unfold sideSign; split <;> norm_num

lemma signs_real (k x : Lattice N) : star (signs k x) = signs k x := by
  rw [signs,star_prod]
  exact prod_congr rfl fun _ _ => by unfold sideSign; split <;> simp

end Paper.CutComparison
end

/-! ## Orthogonal change of variables for the two Wilson operators -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Lat YM.CF.Index.Section
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker

variable {N : ℕ+} (k : Lattice N) (U : GaugeField N)

def move : FieldOp N := diagonal fun p => signs k p.1

lemma move_transpose : (move k)ᵀ = move k := diagonal_transpose _

lemma move_star : star (move k) = move k := by
  rw [star_eq_conjTranspose,move,diagonal_conjTranspose]
  exact congrArg diagonal (funext fun _ => signs_real ..)

lemma move_sq : move k * move k = 1 := by
  rw [move,diagonal_mul_diagonal]
  simp only [signs_sq,diagonal_one]

lemma move_spin (S : Matrix (Fin 4) (Fin 4) ℂ) :
    Carry (move k) (onSpin S) (onSpin S) := by
  unfold Carry
  ext ⟨x,i,u⟩ ⟨y,j,v⟩
  simp only [move,mul_diagonal,diagonal_mul,onSpin,Matrix.of_apply]
  by_cases h : x=y
  · rw [h,mul_comm]
  simp [h]

lemma move_shift (i : Fin 4) :
    Carry (move k) (hopping (anticut N) U i) (hopping k U i) := by
  unfold Carry
  ext ⟨x,s,u⟩ ⟨y,r,v⟩
  simp only [move,mul_diagonal,diagonal_mul,hopping,Matrix.of_apply]
  by_cases h : x+unitStep i = y
  · rw [if_pos h,if_pos h,← h,mul_right_comm]
    exact congrArg (· * _) (one_step k x i) |>.trans (mul_assoc ..)
  simp [h]

lemma move_back (i : Fin 4) :
    Carry (move k) (star (hopping (anticut N) U i)) (star (hopping k U i)) := by
  have m := move_shift k U i
  unfold Carry at *
  have e := congrArg star m
  rw [star_mul,star_mul,move_star] at e
  calc
    _ = move k * (move k * star (hopping (anticut N) U i)) * move k := by
      rw [← mul_assoc,move_sq,one_mul]
    _ = _ := by rw [e,mul_assoc,mul_assoc,move_sq,mul_one]

lemma move_wilson :
    Carry (move k) (hermitianWilson (anticut N) U) (hermitianWilson k U) := by
  exact (move_spin k gammaFive).mul (Carry.one.neg.add (Carry.sum _ fun i =>
    (Carry.one.sub (((move_shift k U i).add (move_back k U i)).smul _)).add
      ((move_spin k (gamma i)).mul (((move_shift k U i).sub (move_back k U i)).smul _))))

end Paper.CutComparison
end

/-! ## Carry the positive Wilson plane and the full overlap matrix across the cut -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Lat YM.CF.Index.Section
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker

variable {N : ℕ+} (k : Lattice N) {U : GaugeField N}

theorem move_plane (h : Regular U) :
    Carry (move k) (positivePart (anticut N) U) (positivePart k U) := by
  unfold positivePart
  have z : Carry (move k) (frame adjointHom U (anticut N)).H (frame adjointHom U k).H := by
    rw [hermitian_is,hermitian_is]
    exact move_wilson k U
  exact z.projector (band _ _ _ (plaq_regular U h)) (band _ _ _ (plaq_regular U h))

theorem move_overlap (h : Regular U) :
    Carry (move k) (overlap (anticut N) U) (overlap k U) := by
  rw [← overlap_is _ _ h,← overlap_is _ _ h,overlap_split,overlap_split]
  exact ((Carry.one.sub (move_spin k gammaFive)).smul _).add
    ((move_spin k gammaFive).mul (move_plane k h))

theorem move_mass (h : Regular U) (m : ℝ) :
    Carry (move k) (massive (anticut N) U m) (massive k U m) := by
  exact (Carry.one.smul _).add ((move_overlap k h).smul _)

lemma charge_fixed :
    (move k)ᵀ * onSpin chargeConj * move k = onSpin chargeConj := by
  have v := move_spin k chargeConj
  unfold Carry at v
  rw [move_transpose,← v,mul_assoc,move_sq,mul_one]

lemma move_det : det (move k) = 1 := by
  have e := pfaffian_congr (pairs N) (onSpin chargeConj) (move k)
  rw [charge_fixed] at e
  exact mul_right_cancel₀ charge_ne (e.symm.trans (one_mul _).symm)

lemma majorana_matrix (h : Regular U) (m : ℝ) :
    (move k)ᵀ * (onSpin chargeConj * massive k U m) * move k =
      onSpin chargeConj * massive (anticut N) U m := by
  have j := (move_spin k chargeConj).mul (move_mass k h m)
  unfold Carry at j
  rw [move_transpose,← j,mul_assoc,move_sq,mul_one]

theorem switched_pfaffian (h : Regular U) (m : ℝ) (J : FieldOp N) :
    gluinoIntegral (anticut N) U m ((move k)ᵀ * J * move k) = gluinoIntegral k U m J := by
  have e := pfaffian_congr (pairs N) (onSpin chargeConj * massive k U m + J) (move k)
  rw [mul_add,add_mul,majorana_matrix k h,move_det,one_mul] at e
  exact congrArg (· / pfaffian (pairs N) (onSpin chargeConj)) e

end Paper.CutComparison
end

/-! ## The original Gaussian, Berezin orientation and contact subtraction -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Lat YM.CF.Index.Section
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker

variable {N : ℕ+} (k : Lattice N)

theorem transport (U : GaugeField N) (h : Regular U) (m : ℝ) (O : Grassmann N) :
    berezin (gaussian (onSpin chargeConj * massive (anticut N) U m) * subst (move k) O) =
      berezin (gaussian (onSpin chargeConj * massive k U m) * O) := by
  have z := berezin_subst (move k) (gaussianOn (onSpin chargeConj * massive k U m) * O)
  rw [map_mul,gaussian_subst,majorana_matrix k h,move_det,one_mul] at z
  exact z

theorem transport_zero (U : GaugeField N) (h : Regular U) (O : Grassmann N) :
    berezin (gaussian (onSpin chargeConj * overlap (anticut N) U) * subst (move k) O) =
      berezin (gaussian (onSpin chargeConj * overlap k U) * O) := by
  simpa only [massless] using transport k U h 0 O

lemma gen_sign (x : Lattice N) (α : Fin 4) (i : Fin 3) :
    subst (move k) (gluino (x,α,i)) = signs k x • gluino (x,α,i) := by
  change subst (move k) (gen (x,α,i)) = signs k x • gen (x,α,i)
  rw [subst_gen,Finset.sum_eq_single (x,α,i)]
  · rw [move,diagonal_apply_eq]
  · intro q _ j
    rw [move,diagonal_apply_ne _ j.symm,zero_smul]
  simp

lemma even_sign (x : Lattice N) (α β : Fin 4) (i j : Fin 3) :
    subst (move k) (gluino (x,α,i) * gluino (x,β,j)) = gluino (x,α,i) * gluino (x,β,j) := by
  rw [map_mul,gen_sign,gen_sign,smul_mul_assoc,mul_smul_comm,smul_smul,signs_sq,one_smul]

lemma bilinear_sign (x : Lattice N) (U : GaugeField (N*2)) (b : Bool) :
    subst (move k) (latticeField x U (.bilinear b)) = latticeField x U (.bilinear b) := by
  simp only [latticeField,map_sub,map_sum,map_smul,even_sign,map_nsmul,map_one]

lemma strength_sign (x : Lattice N) (U : GaugeField (N*2)) (ρ σ α : Fin 4) :
    subst (move k) (latticeField x U (.strength ρ σ α)) =
      signs k x • latticeField x U (.strength ρ σ α) := by
  simp only [latticeField,map_sum,map_smul,gen_sign,Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm ..

end Paper.CutComparison
end

/-! ## Change of seam for the entire target word without reordering -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Lat YM.CF.Index.Section
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker

variable {N : ℕ+} {r : ℕ}

def localSign (k x : Lattice N) : Field → ℂ
  | .bilinear _ => 1
  | .strength _ _ _ => signs k x

lemma field_move (k x : Lattice N) (U : GaugeField (N*2)) (m : Field) :
    subst (move k) (latticeField x U m) = localSign k x m • latticeField x U m := by
  cases m with
  | bilinear b => rw [bilinear_sign,localSign,one_smul]
  | strength => exact strength_sign ..

def word (k : Lattice N) (Z : Matrix Field Field ℂ) (l : Fin r → Field)
    (x : Fin r → Lattice N) (U : GaugeField (N*2)) : Grassmann N :=
  (List.ofFn fun j => ∑ m, Z (l j) m • (localSign k (x j) m • latticeField (x j) U m)).prod

lemma ordered_move (k : Lattice N) (Z : Matrix Field Field ℂ) (l : Fin r → Field)
    (x : Fin r → Lattice N) (U : GaugeField (N*2)) :
    subst (move k) ((List.ofFn fun j => ∑ m, Z (l j) m • latticeField (x j) U m).prod) =
      word k Z l x U := by
  simp only [map_list_prod,List.map_ofFn,Function.comp_def,map_sum,map_smul,field_move,word]

def endIntegral (β : ℝ) (c : SU2 → ℝ) (O : GaugeField (N*2) → Grassmann N) : ℂ :=
  ∫ U, (wilsonWeight β c U : ℂ) *
    berezin (gaussian (onSpin chargeConj * overlap (anticut N) (fermionLinks U)) * O U)
      ∂gaugeMeasure (N*2)

variable (β : ℝ) {c : SU2 → ℝ} (h : IsCutoff c)
include h

theorem end_integral (O : GaugeField (N*2) → Grassmann N) :
    endIntegral β c (fun U => subst (move (opposite N)) (O U)) = latticeIntegral β c O := by
  apply integral_congr_ae
  refine ae_of_all _ fun U => ?_
  dsimp only
  by_cases v : wilsonWeight β c U = 0
  · simp [v]
  rw [transport_zero _ _ ((wilsonFamily N β h).regular U v)]
  rfl

theorem end_one :
    endIntegral (N:=N) β c 1 = latticeIntegral (N:=N) β c 1 := by
  change endIntegral β c (fun _ => (1:Grassmann N)) = latticeIntegral β c (fun _ => 1)
  simpa only [map_one] using end_integral β h (fun _ => (1:Grassmann N))

theorem full_correlation (a : ℝ) (Z : Matrix Field Field ℂ) (l : Fin r → Field)
    (f : (Fin r → Space) → ℂ) :
    latticeCorrelation (N:=N) a β c Z l f =
      ∑ x : Fin r → Lattice N, (a:ℂ)^(4*r) * f (fun j => position a (x j)) *
        (endIntegral β c (word (opposite N) Z l x) / endIntegral (N:=N) β c 1) := by
  rw [latticeCorrelation,end_one β h]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [expectation,← end_integral β h]
  simp only [ordered_move]
  rfl

end Paper.CutComparison
end
