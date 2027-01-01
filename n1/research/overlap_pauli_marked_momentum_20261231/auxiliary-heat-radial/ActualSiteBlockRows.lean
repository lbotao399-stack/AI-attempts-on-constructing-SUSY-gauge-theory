import ActualGroupedSlack
import Mathlib.Analysis.SpecificLimits.Normed

/-! Connected endpoint weights in the literal physical SITE-block
Hilbert–Schmidt norm. Count sites, not twelve component slots again.
The correct identity block costs sqrt(12), not one. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Step18Aux.LocalHeat.Radial
open Paper Matrix
open scoped BigOperators
variable {N:ℕ+}

def siteBall (x:Paper.Lattice N) (r:ℕ) : Finset (Paper.Lattice N) :=
  Finset.univ.filter fun y=>Paper.distance x y≤r

def siteBallEmbed (x:Paper.Lattice N) (r:ℕ) (y:↥(siteBall x r)) :
    Fin 4→LocalHeat.IntBox r :=
  fun i=>⟨YM.Lattice.lift (x-y.val) i,by
    have hy:Paper.distance x y.val≤r := (Finset.mem_filter.mp y.property).2
    have hi: (YM.Lattice.lift (x-y.val) i).natAbs≤r :=
      (YM.Lattice.component_le (x-y.val) i).trans hy
    apply Finset.mem_Icc.mpr
    omega⟩

theorem siteBallEmbed_injective (x:Paper.Lattice N) (r:ℕ) :
    Function.Injective (siteBallEmbed x r) := by
  intro y z h
  apply Subtype.ext
  have hh:YM.Lattice.lift (x-y.val)=YM.Lattice.lift (x-z.val) := by
    funext i
    exact congrArg (fun a=>(a i).val) h
  have hw:=congrArg (YM.Lattice.wrap N) hh
  simp only [YM.Lattice.wrap_lift] at hw
  exact sub_right_injective hw

theorem siteBall_card (x:Paper.Lattice N) (r:ℕ) :
    (siteBall x r).card≤(2*r+1)^4 := by
  have h:=Fintype.card_le_of_injective (siteBallEmbed x r) (siteBallEmbed_injective x r)
  rwa [Fintype.card_coe,Fintype.card_fun,LocalHeat.card_IntBox,Fintype.card_fin] at h

def siteWeight (s:ℝ) (x y:Paper.Lattice N) : ℝ := Real.exp (s*Paper.distance x y)

theorem siteWeight_nonneg (s:ℝ) (x y:Paper.Lattice N) : 0≤siteWeight s x y := Real.exp_nonneg _

theorem siteWeight_triangle {s:ℝ} (hs:0≤s) (x y z:Paper.Lattice N) :
    siteWeight s x z≤siteWeight s x y*siteWeight s y z := by
  unfold siteWeight
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h:(Paper.distance x z:ℝ)≤Paper.distance x y+Paper.distance y z := by
    exact_mod_cast YM.Lattice.separation_triangle x y z
  nlinarith [mul_le_mul_of_nonneg_left h hs]

def blockRow (s:ℝ) (A:FieldOp N) (x:Paper.Lattice N) : ℝ :=
  ∑ y,siteWeight s x y*hsNorm (siteBlock A x y)

def BlockRows (s C:ℝ) (A:FieldOp N) : Prop := ∀ x,blockRow s A x≤C

def BlockCols (s C:ℝ) (A:FieldOp N) : Prop :=
  ∀ x,∑ y,siteWeight s x y*hsNorm (siteBlock A y x)≤C

theorem block_rows_star {s C:ℝ} {A:FieldOp N} :
    BlockRows s C (star A)↔BlockCols s C A := by
  constructor <;> intro h x <;> simpa [blockRow,siteBlock_star,hsNorm_star] using h x

theorem block_cols_star {s C:ℝ} {A:FieldOp N} :
    BlockCols s C (star A)↔BlockRows s C A := by rw [←block_rows_star,star_star]

theorem block_rows_mul {s ACost BCost:ℝ} (hs:0≤s) (hB:0≤BCost) {A B:FieldOp N}
    (ha:BlockRows s ACost A) (hb:BlockRows s BCost B) :
    BlockRows s (ACost*BCost) (A*B) := by
  intro x
  calc
    blockRow s (A*B) x≤∑ y,∑ z,(siteWeight s x z*hsNorm (siteBlock A x z))*
        (siteWeight s z y*hsNorm (siteBlock B z y)) := by
      unfold blockRow
      apply Finset.sum_le_sum
      intro y _
      rw [siteBlock_mul]
      calc
        _≤siteWeight s x y*(∑ z:Paper.Lattice N,hsNorm (siteBlock A x z*siteBlock B z y)) :=
          mul_le_mul_of_nonneg_left (hsNorm_sum _ _) (siteWeight_nonneg ..)
        _=∑ z:Paper.Lattice N,siteWeight s x y*hsNorm (siteBlock A x z*siteBlock B z y) := by rw [Finset.mul_sum]
        _≤_ := by
          apply Finset.sum_le_sum
          intro z _
          calc
            _≤siteWeight s x y*(hsNorm (siteBlock A x z)*hsNorm (siteBlock B z y)) :=
              mul_le_mul_of_nonneg_left (hsNorm_mul ..) (siteWeight_nonneg ..)
            _≤(siteWeight s x z*siteWeight s z y)*(hsNorm (siteBlock A x z)*hsNorm (siteBlock B z y)) :=
              mul_le_mul_of_nonneg_right (siteWeight_triangle hs x z y) (mul_nonneg (hsNorm_nonneg _) (hsNorm_nonneg _))
            _=_ := by ring
    _=∑ z,(siteWeight s x z*hsNorm (siteBlock A x z))*blockRow s B z := by rw [Finset.sum_comm]; simp_rw [blockRow,Finset.mul_sum]
    _≤∑ z,(siteWeight s x z*hsNorm (siteBlock A x z))*BCost :=
      Finset.sum_le_sum fun z _=>mul_le_mul_of_nonneg_left (hb z) (mul_nonneg (siteWeight_nonneg ..) (hsNorm_nonneg _))
    _=blockRow s A x*BCost := by simp_rw [blockRow,Finset.sum_mul]
    _≤_ := mul_le_mul_of_nonneg_right (ha x) hB

theorem block_cols_mul {s ACost BCost:ℝ} (hs:0≤s) (hA:0≤ACost) {A B:FieldOp N}
    (ha:BlockCols s ACost A) (hb:BlockCols s BCost B) :
    BlockCols s (ACost*BCost) (A*B) := by
  rw [←block_rows_star,star_mul,mul_comm ACost BCost]
  exact block_rows_mul hs hA (block_rows_star.mpr hb) (block_rows_star.mpr ha)

theorem siteBlock_one (x y:Paper.Lattice N) :
    siteBlock (1:FieldOp N) x y=if x=y then 1 else 0 := by
  ext p q
  by_cases h:x=y
  · subst y
    simp [siteBlock,Matrix.one_apply]
  · simp [siteBlock,h]

theorem hsNorm_one : hsNorm (1:SiteBlock)=Real.sqrt 12 := by
  unfold hsNorm hsSq
  congr 1
  have he (p:Fiber) : (∑ q:Fiber,‖(1:SiteBlock) p q‖^2)=1 := by
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hq
      rw [Matrix.one_apply_ne hq.symm,norm_zero]
      norm_num
    · simp
  simp_rw [he]
  simp [Fiber]

theorem block_rows_one (s:ℝ) : BlockRows s (Real.sqrt 12) (1:FieldOp N) := by
  intro x
  unfold blockRow
  rw [Finset.sum_eq_single x]
  · have hd : Paper.distance x x=0 := YM.Lattice.separation_self x
    simp [siteBlock_one,siteWeight,hd,hsNorm_one]
  · intro y _ h
    simp [siteBlock_one,h.symm,hsNorm_zero]
  · simp

theorem block_rows_pow {s C:ℝ} (hs:0≤s) (hC:0≤C) {A:FieldOp N}
    (ha:BlockRows s C A) (j:ℕ) :
    BlockRows s (Real.sqrt 12*C^j) (A^j) := by
  induction j with
  | zero => simpa using block_rows_one (N:=N) s
  | succ j ih =>
    rw [pow_succ A,pow_succ C,←mul_assoc]
    exact block_rows_mul hs hC ih ha

/-- Exact site count, weighted support radius, and one HS per block. -/
theorem block_rows_bounded_support {s C:ℝ} (hs:0≤s) (hC:0≤C) {A:FieldOp N}
    (r:ℕ) (hstop:∀ x y, r<Paper.distance x y→siteBlock A x y=0)
    (hBound:∀ x y,hsNorm (siteBlock A x y)≤C) :
    BlockRows s ((2*(r:ℝ)+1)^4*C*Real.exp (s*r)) A := by
  intro x
  unfold blockRow
  calc
    _≤∑ y:Paper.Lattice N,if Paper.distance x y≤r then C*Real.exp (s*r) else 0 := by
      apply Finset.sum_le_sum
      intro y _
      by_cases hy:Paper.distance x y≤r
      · rw [if_pos hy,mul_comm]
        have hw:siteWeight s x y≤Real.exp (s*r) := by
          unfold siteWeight
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hy) hs)
        exact mul_le_mul (hBound x y) hw (siteWeight_nonneg ..) hC
      · rw [if_neg hy,hstop x y (lt_of_not_ge hy),hsNorm_zero,mul_zero]
    _=((siteBall x r).card:ℝ)*(C*Real.exp (s*r)) := by
      rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      rfl
    _≤_ := by
      have h:((siteBall x r).card:ℝ)≤(2*(r:ℝ)+1)^4 := by exact_mod_cast siteBall_card x r
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h (mul_nonneg hC (Real.exp_nonneg _))

open scoped Matrix.Norms.L2Operator
open YM.CF YM.CF.Lat

theorem clippedSlack_power_rows (cut:Paper.Lattice N) (U:GaugeField N) (k:ℕ) {s:ℝ} (hs:0≤s) :
    BlockRows s ((4*(k:ℝ)+1)^4*(2*Real.sqrt 12*rho^k)*Real.exp (s*(2*k))) (clippedSlackPower cut U k) := by
  have hh:=block_rows_bounded_support hs
    (mul_nonneg (by positivity : 0≤2*Real.sqrt 12) (pow_nonneg rho_pos.le k))
    (2*k) (A:=clippedSlackPower cut U k)
    (fun x y h=>by rw [clippedSlackPower,block_assemble]; exact clippedSlackBlock_stops cut U k x y h)
    (fun x y=>by rw [clippedSlackPower,block_assemble]; exact clippedSlackBlock_global_bound cut U k x y)
  convert hh using 2 <;> push_cast <;> ring

theorem clippedSlack_power_cols (cut:Paper.Lattice N) (U:GaugeField N) (k:ℕ) {s:ℝ} (hs:0≤s) :
    BlockCols s ((4*(k:ℝ)+1)^4*(2*Real.sqrt 12*rho^k)*Real.exp (s*(2*k))) (clippedSlackPower cut U k) := by
  apply block_rows_star.mp
  rw [(clippedSlackPower_selfadjoint cut U k).star_eq]
  exact clippedSlack_power_rows cut U k hs

#print axioms siteBall_card
#print axioms block_rows_mul
#print axioms block_cols_mul
#print axioms hsNorm_one
#print axioms block_rows_pow
#print axioms block_rows_bounded_support
#print axioms clippedSlack_power_rows
#print axioms clippedSlack_power_cols
end Step18Aux.LocalHeat.Radial
