import Mathlib

/-! Actual finite registered rank/energy counter algebra. Counter coordinates
are external tags, never a new physical random variable or integration. -/
set_option linter.unusedSectionVars false
namespace XuGap.ActualRankEnergyCounter851
open scoped BigOperators
noncomputable section
variable {Ω : Type*} [Fintype Ω]
variable {R E : ℕ} [NeZero R] [NeZero E]

def actualCounter (rank : Ω→ℤ) (energy : Ω→ℕ) (weight : Ω→ℂ) :
    ZMod R × ZMod E → ℂ :=
  fun k => ∑ ω, if k=((rank ω : ZMod R),(energy ω : ZMod E)) then weight ω else 0

/-- Exact finite readout of a register; this is linear, not a product of
separately normalized moment bounds. -/
theorem actualCounter_read (rank : Ω→ℤ) (energy : Ω→ℕ) (weight : Ω→ℂ)
    (f : ZMod R × ZMod E → ℂ):
    ∑ k, f k * actualCounter (R:=R) (E:=E) rank energy weight k =
      ∑ ω, f ((rank ω : ZMod R),(energy ω : ZMod E))*weight ω:=by
  unfold actualCounter
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  simp [mul_ite]

theorem actualCounter_l1 (rank : Ω→ℤ) (energy : Ω→ℕ) (weight : Ω→ℂ):
    ∑ k, ‖actualCounter (R:=R) (E:=E) rank energy weight k‖≤∑ ω,‖weight ω‖:=by
  unfold actualCounter
  calc
    _ ≤ ∑ k : ZMod R × ZMod E, ∑ ω, ‖if k=((rank ω : ZMod R),(energy ω : ZMod E)) then weight ω else 0‖ :=
      Finset.sum_le_sum fun _ _=>norm_sum_le _ _
    _ = _ := by rw [Finset.sum_comm]; simp [apply_ite norm]

theorem rank_noWrap (d:ℤ)(h : -(R:ℤ) < 2*d ∧ 2*d≤(R:ℤ)):
    (d:ZMod R).valMinAbs=d:=by
  exact (ZMod.valMinAbs_spec (d:ZMod R) d).2 ⟨rfl,by simpa [mul_comm] using h⟩

def highRead (lam:ℝ) (A:ℕ) (k:ZMod R×ZMod E):ℂ :=
  if A≤k.2.val then (k.1.valMinAbs:ℂ)*(Real.exp (-lam*(k.2.val:ℝ)):ℂ) else 0

/-- Actual counter upper bin readout: the compensating exponential is removed
once at final linear extraction. The signed rank is the physical installed
integer provided the declared counter does not wrap. -/
theorem actual_highCounter_identity (rank:Ω→ℤ)(energy:Ω→ℕ)(weight:Ω→ℂ)(lam:ℝ)(A:ℕ)
    (hr:∀ ω,-(R:ℤ)<2*rank ω ∧ 2*rank ω≤(R:ℤ))
    (he:∀ ω,energy ω<E):
    ∑ k, highRead (R:=R) (E:=E) lam A k *
      actualCounter (R:=R) (E:=E) rank energy (fun ω=>weight ω*(Real.exp (lam*(energy ω:ℝ)):ℂ)) k =
      ∑ ω,if A≤energy ω then (rank ω:ℂ)*weight ω else 0:=by
  rw [actualCounter_read]
  apply Finset.sum_congr rfl
  intro ω _
  unfold highRead
  rw [rank_noWrap (rank ω) (hr ω),ZMod.val_natCast_of_lt (he ω)]
  split
  · have hh : (Real.exp (-lam*(energy ω:ℝ)):ℂ)*(Real.exp (lam*(energy ω:ℝ)):ℂ)=1:=by
      rw [←Complex.ofReal_mul,←Real.exp_add,show -lam*(energy ω:ℝ)+lam*(energy ω:ℝ)=0 by ring,Real.exp_zero,Complex.ofReal_one]
    calc
      _ = (rank ω:ℂ)*weight ω*((Real.exp (-lam*(energy ω:ℝ)):ℂ)*(Real.exp (lam*(energy ω:ℝ)):ℂ)) :=by ring
      _ = _ := by rw [hh,mul_one]
  · simp

/-- Uniform rank decode bound from the literal finite register width. -/
theorem rankDecode_bound (k:ZMod R):‖(k.valMinAbs:ℂ)‖≤(R:ℝ):=by
  rw [Complex.norm_intCast,abs_le]
  have h1:=k.valMinAbs_mem_Ioc.1
  have h2:=k.valMinAbs_mem_Ioc.2
  constructor
  · exact_mod_cast (show -(R:ℤ)≤k.valMinAbs by change -(R:ℤ)<k.valMinAbs*2 at h1; omega)
  · exact_mod_cast (show k.valMinAbs≤(R:ℤ) by change k.valMinAbs*2≤(R:ℤ) at h2; omega)

omit [NeZero E] in
theorem highRead_bound (lam:ℝ)(A:ℕ)(hl:0≤lam)(k:ZMod R×ZMod E):
    ‖highRead lam A k‖≤(R:ℝ)*Real.exp (-lam*(A:ℝ)):=by
  unfold highRead
  split
  · rename_i h
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul (rankDecode_bound k.1) (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (Nat.cast_nonneg _)
    have h' : (A:ℝ)≤(k.2.val:ℝ):=by exact_mod_cast h
    nlinarith
  · simp
    positivity

/-- The high-bin signed coefficient is bounded by the very same counter
ℓ¹ pressure times the final readout cost, not a separate probability. -/
theorem highCounter_pressure (rank:Ω→ℤ)(energy:Ω→ℕ)(weight:Ω→ℂ)(lam:ℝ)(A:ℕ)(H:ℝ)
    (hl:0≤lam)
    (hr:∀ ω,-(R:ℤ)<2*rank ω ∧ 2*rank ω≤(R:ℤ))
    (he:∀ ω,energy ω<E)
    (hPressure:∑ k,‖actualCounter (R:=R) (E:=E) rank energy
      (fun ω=>weight ω*(Real.exp (lam*(energy ω:ℝ)):ℂ)) k‖≤H):
    ‖∑ ω,if A≤energy ω then (rank ω:ℂ)*weight ω else 0‖≤
      (R:ℝ)*Real.exp (-lam*(A:ℝ))*H:=by
  rw [←actual_highCounter_identity (R:=R) (E:=E) rank energy weight lam A hr he]
  apply (norm_sum_le _ _).trans
  simp only [norm_mul]
  calc
    _ ≤ ∑ k:ZMod R×ZMod E,((R:ℝ)*Real.exp (-lam*(A:ℝ)))*
      ‖actualCounter rank energy (fun ω=>weight ω*(Real.exp (lam*(energy ω:ℝ)):ℂ)) k‖ :=
      Finset.sum_le_sum fun k _=>mul_le_mul_of_nonneg_right (highRead_bound lam A hl k) (norm_nonneg _)
    _ ≤ _ := by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hPressure (by positivity)

/-- Actual finite lower-bin split: all bin weights of one source occurrence
sum to one before signed extraction. The low-energy residual must be
paid by the independently established physical high-flux/error event. -/
theorem smooth_bin_split {B:Type*}[Fintype B](rank:Ω→ℤ)(weight:Ω→ℂ)
    (digit:Ω→B→ℕ)(μ:Ω→B→ℝ)(A:ℕ)
    (hμ:∀ ω,∑ b,μ ω b=1):
    (∑ ω,(rank ω:ℂ)*weight ω)=
      (∑ ω,∑ b,if A≤digit ω b then (rank ω:ℂ)*(weight ω*(μ ω b:ℂ)) else 0)+
      (∑ ω,∑ b,if A≤digit ω b then 0 else (rank ω:ℂ)*(weight ω*(μ ω b:ℂ))):=by
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  rw [←Finset.sum_add_distrib]
  have h:∀ b,(if A≤digit ω b then (rank ω:ℂ)*(weight ω*(μ ω b:ℂ)) else 0)+
      (if A≤digit ω b then 0 else (rank ω:ℂ)*(weight ω*(μ ω b:ℂ)))=
      ((rank ω:ℂ)*weight ω)*(μ ω b:ℂ):=by
    intro b; split_ifs<;>simp [mul_assoc]
  simp_rw [h]
  rw [←Finset.mul_sum,←Complex.ofReal_sum,hμ,Complex.ofReal_one,mul_one]

/-- The lower-bin complement has a true quantitative action implication.
The summed lower-bin error is paid once across actual births. -/
theorem low_bin_energy {B:Type*}[Fintype B](trueEnergy:Ω→ℝ)
    (digit:Ω→B→ℕ)(μ:Ω→B→ℝ)(A m:ℕ)(δ:ℝ)
    (hδ:0≤δ)
    (hLower:∀ ω b,0<μ ω b→trueEnergy ω≤δ*(digit ω b:ℝ)+2*δ*(m:ℝ))
    (ω:Ω)(b:B)(hμ:0<μ ω b)(hLow:digit ω b<A):
    trueEnergy ω≤δ*(A:ℝ)+2*δ*(m:ℝ):=by
  have h : (digit ω b:ℝ)≤(A:ℝ):=by exact_mod_cast hLow.le
  exact (hLower ω b hμ).trans (add_le_add (mul_le_mul_of_nonneg_left h hδ) (le_refl _))

/-- On each actual birth the lower-bin polynomial is norm-one relative to
the genuine enhanced mark exp(lam*E). This is one source occurrence,
not a new independently normalized law. -/
theorem lower_bin_mark_l1 {B:Type*}[Fintype B](μ:B→ℝ)(digit:B→ℕ)(δ Etrue lam:ℝ)
    (hμ:∀ b,0≤μ b)(hSum:∑ b,μ b=1)(hl:0≤lam)
    (hLower:∀ b,0<μ b→δ*(digit b:ℝ)≤Etrue):
    (∑ b,‖(μ b:ℂ)*(Real.exp (lam*(δ*(digit b:ℝ)-Etrue)):ℂ)‖)≤1:=by
  rw [←hSum]
  apply Finset.sum_le_sum
  intro b _
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (hμ b),abs_of_pos (Real.exp_pos _)]
  by_cases hb:μ b=0
  · simp [hb]
  · have hpos:0<μ b:=lt_of_le_of_ne (hμ b) (Ne.symm hb)
    have he : Real.exp (lam*(δ*(digit b:ℝ)-Etrue))≤1 := by
      rw [←Real.exp_zero]
      exact Real.exp_le_exp.mpr (mul_nonpos_of_nonneg_of_nonpos hl (sub_nonpos.mpr (hLower b hpos)))
    simpa using mul_le_mul_of_nonneg_left he (hμ b)

section Convolution
variable {G:Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
def registerMonomial (g:G)(z:ℂ):G→ℂ:=fun k=>if k=g then z else 0
def registerMul (A B:G→ℂ):G→ℂ:=fun k=>∑ j,A j*B (k-j)
def registerNorm (A:G→ℂ):ℝ:=∑ j,‖A j‖
/-- Local chronological rank + energy digits multiply by exact addition in the
finite register, with no extraction or normalization between births. -/
theorem registerMonomial_mul (g h:G)(z w:ℂ):
    registerMul (registerMonomial g z) (registerMonomial h w)=registerMonomial (g+h) (z*w):=by
  funext k
  unfold registerMul registerMonomial
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have hEq:k-g=h ↔ k=g+h:=by rw [sub_eq_iff_eq_add,add_comm]
  simp [hEq,mul_ite]
/-- A shared external finite group register is a Banach algebra in coefficient
ℓ¹. Thus neutral local source tags do not add a pressure cost. -/
theorem registerMul_norm (A B:G→ℂ):
    registerNorm (registerMul A B)≤registerNorm A*registerNorm B:=by
  unfold registerNorm registerMul
  calc
    _ ≤ ∑ k:G,∑ j:G,‖A j*B (k-j)‖:=Finset.sum_le_sum fun _ _=>norm_sum_le _ _
    _ = _ := by
      simp only [norm_mul]
      rw [Finset.sum_comm,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [←Finset.mul_sum]
      congr 1
      exact Fintype.sum_equiv (Equiv.subRight j) _ _ (fun k=>rfl)
end Convolution
end
end XuGap.ActualRankEnergyCounter851
#print axioms XuGap.ActualRankEnergyCounter851.registerMonomial_mul
#print axioms XuGap.ActualRankEnergyCounter851.registerMul_norm
#print axioms XuGap.ActualRankEnergyCounter851.lower_bin_mark_l1
#print axioms XuGap.ActualRankEnergyCounter851.smooth_bin_split
#print axioms XuGap.ActualRankEnergyCounter851.low_bin_energy
#print axioms XuGap.ActualRankEnergyCounter851.highRead_bound
#print axioms XuGap.ActualRankEnergyCounter851.highCounter_pressure
#print axioms XuGap.ActualRankEnergyCounter851.actualCounter_read
#print axioms XuGap.ActualRankEnergyCounter851.actualCounter_l1
#print axioms XuGap.ActualRankEnergyCounter851.rank_noWrap
#print axioms XuGap.ActualRankEnergyCounter851.actual_highCounter_identity
