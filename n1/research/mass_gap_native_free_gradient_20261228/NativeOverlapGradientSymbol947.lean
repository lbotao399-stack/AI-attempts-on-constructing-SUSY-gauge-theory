import Mathlib
namespace XuGap.NativeOverlapGradientSymbol947
noncomputable section
open scoped BigOperators
open Real

def wilsonZ (p:Fin 4→ℝ) (i:Fin 4) := 1-Real.cos (p i)
def wilsonT (p:Fin 4→ℝ) := ∑ i:Fin 4,wilsonZ p i
def wilsonS2 (p:Fin 4→ℝ) := ∑ i:Fin 4,(Real.sin (p i))^2
def wilsonW (p:Fin 4→ℝ) := wilsonT p-1
def wilsonOmega (p:Fin 4→ℝ) := Real.sqrt ((wilsonW p)^2+wilsonS2 p)

/-- The free Wilson mass-one overlap symbol denominator is uniformly
nonzero, and controls the native gradient exactly, with no infrared
gap assumption. -/
theorem wilsonOmega_ge_one (p:Fin 4→ℝ) : 1≤wilsonOmega p := by
  have hz (i:Fin 4) : 0≤wilsonZ p i:=sub_nonneg.mpr (Real.cos_le_one _)
  have hs (i:Fin 4) : (Real.sin (p i))^2=2*wilsonZ p i-(wilsonZ p i)^2 := by
    unfold wilsonZ
    nlinarith [Real.sin_sq_add_cos_sq (p i)]
  have hsum : ∑ i:Fin 4,(wilsonZ p i)^2≤(wilsonT p)^2 := by
    unfold wilsonT
    simp only [Fin.sum_univ_four]
    nlinarith [mul_nonneg (hz 0) (hz 1),mul_nonneg (hz 0) (hz 2),mul_nonneg (hz 0) (hz 3),
      mul_nonneg (hz 1) (hz 2),mul_nonneg (hz 1) (hz 3),mul_nonneg (hz 2) (hz 3)]
  have he : wilsonS2 p=2*wilsonT p-∑ i:Fin 4,(wilsonZ p i)^2 := by
    unfold wilsonS2 wilsonT
    simp_rw [hs,Finset.sum_sub_distrib,←Finset.mul_sum]
  have hh : 1≤(wilsonW p)^2+wilsonS2 p:=by unfold wilsonW; rw [he]; nlinarith only [hsum]
  unfold wilsonOmega
  simpa using Real.sqrt_le_sqrt hh

theorem wilsonT_bounds (p:Fin 4→ℝ) : 0≤wilsonT p ∧ wilsonT p≤8 := by
  constructor
  · exact Finset.sum_nonneg (fun i _=>sub_nonneg.mpr (Real.cos_le_one _))
  · unfold wilsonT
    calc
      _≤∑ i:Fin 4,(2:ℝ):=Finset.sum_le_sum (fun i _=>by unfold wilsonZ; linarith [Real.neg_one_le_cos (p i)])
      _=_:=by norm_num

theorem small_wilson_bounds (p:Fin 4→ℝ) (ht:wilsonT p≤1) :
    wilsonT p≤wilsonS2 p ∧ wilsonOmega p≤2 ∧ -1≤wilsonW p := by
  have hz (i:Fin 4) : 0≤wilsonZ p i:=sub_nonneg.mpr (Real.cos_le_one _)
  have hz' (i:Fin 4) : wilsonZ p i≤1:=(Finset.single_le_sum (fun k _=>hz k) (Finset.mem_univ i)).trans ht
  have hsi (i:Fin 4) : wilsonZ p i≤(Real.sin (p i))^2 ∧ (Real.sin (p i))^2≤2*wilsonZ p i := by
    have he := Real.sin_sq_add_cos_sq (p i)
    have h := mul_nonneg (hz i) (sub_nonneg.mpr (hz' i))
    have h' := sq_nonneg (wilsonZ p i)
    unfold wilsonZ at *
    constructor <;> nlinarith
  have hlo : wilsonT p≤wilsonS2 p := Finset.sum_le_sum (fun i _=>(hsi i).1)
  have hhi : wilsonS2 p≤2*wilsonT p := by
    unfold wilsonS2 wilsonT
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _=>(hsi i).2)
  refine ⟨hlo,?_,by unfold wilsonW; linarith [(wilsonT_bounds p).1]⟩
  have hW : -1≤wilsonW p ∧ wilsonW p≤0:=by unfold wilsonW; constructor <;> linarith [(wilsonT_bounds p).1]
  have hh : (wilsonW p)^2+wilsonS2 p≤4:=by
    have h :=mul_nonneg (show 0≤wilsonW p+1 by linarith [hW.1]) (show 0≤1-wilsonW p by linarith [hW.2])
    nlinarith only [h,hhi,ht]
  unfold wilsonOmega
  exact (Real.sqrt_le_sqrt hh).trans_eq (by norm_num)

def overlapEnergy (p:Fin 4→ℝ) : ℝ := (1+wilsonW p/wilsonOmega p)/2

/-- Actual free native overlap scalar squared singular value controls
the entire ordinary lattice forward-gradient symbol uniformly, even
at p=0. This is the crucial free core of original Band(4). -/
theorem overlap_gradient_symbol_bound (p:Fin 4→ℝ) : 2*wilsonT p≤32*overlapEnergy p := by
  have hω : 0 < wilsonOmega p := lt_of_lt_of_le zero_lt_one (wilsonOmega_ge_one p)
  have hωsq : (wilsonOmega p)^2=(wilsonW p)^2+wilsonS2 p := by
    unfold wilsonOmega
    apply Real.sq_sqrt
    exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun _ _=>sq_nonneg _))
  by_cases ht:1≤wilsonT p
  · have hW:0≤wilsonW p:=sub_nonneg.mpr ht
    have hE : (1:ℝ)/2≤overlapEnergy p:=by
      unfold overlapEnergy
      linarith [div_nonneg hW hω.le]
    linarith [(wilsonT_bounds p).2]
  · have ht':wilsonT p≤1:=le_of_not_ge ht
    have h:=small_wilson_bounds p ht'
    have hW : wilsonW p≤0:=sub_nonpos.mpr ht'
    have hm : 0<wilsonOmega p-wilsonW p:=by linarith
    have hsum : 0≤wilsonOmega p+wilsonW p := by linarith [wilsonOmega_ge_one p,h.2.2]
    have hE : overlapEnergy p=(wilsonOmega p+wilsonW p)/(2*wilsonOmega p) := by
      unfold overlapEnergy
      rw [show (1:ℝ)+wilsonW p/wilsonOmega p=(wilsonOmega p+wilsonW p)/wilsonOmega p by rw [add_div,div_self hω.ne'],div_div,mul_comm (wilsonOmega p)]
    have hrat : overlapEnergy p=wilsonS2 p/(2*wilsonOmega p*(wilsonOmega p-wilsonW p)) := by
      rw [hE]
      have hprod : (wilsonOmega p+wilsonW p)*(wilsonOmega p-wilsonW p)=wilsonS2 p := by nlinarith only [hωsq]
      apply (div_eq_div_iff (by positivity : 2*wilsonOmega p≠0) (by positivity : 2*wilsonOmega p*(wilsonOmega p-wilsonW p)≠0)).mpr
      calc
        _=(2*wilsonOmega p)*((wilsonOmega p+wilsonW p)*(wilsonOmega p-wilsonW p)):=by ring
        _=_:=by rw [hprod]; ring
    have hden : 2*wilsonOmega p*(wilsonOmega p-wilsonW p)≤12 := by
      have hd : wilsonOmega p-wilsonW p≤3:=by linarith [h.2.1,h.2.2]
      nlinarith [mul_le_mul h.2.1 hd hm.le (show (0:ℝ)≤2 by norm_num)]
    have hS : 0≤wilsonS2 p:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
    have hlower : wilsonS2 p/12≤overlapEnergy p := by
      rw [hrat]
      exact div_le_div_of_nonneg_left hS (by positivity) hden
    linarith [h.1,(wilsonT_bounds p).1]

end
end XuGap.NativeOverlapGradientSymbol947
#print axioms XuGap.NativeOverlapGradientSymbol947.wilsonOmega_ge_one
#print axioms XuGap.NativeOverlapGradientSymbol947.wilsonT_bounds
#print axioms XuGap.NativeOverlapGradientSymbol947.small_wilson_bounds
#print axioms XuGap.NativeOverlapGradientSymbol947.overlap_gradient_symbol_bound
