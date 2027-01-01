import B7ActualOldDoubledQuadraticPhysicalCurl432

/-! Exact nonzero-mode Maxwell transverse projection/inverse.
No inverse at the Wilson harmonic zero mode. -/
noncomputable section
namespace B7ActualDoubledQuadratic
open scoped BigOperators ComplexConjugate

theorem pair_self (d:Fin 4→ℂ) : hermitianPair d d=(sqLength d:ℂ) := by
  simp only [hermitianPair,sqLength,Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self]

theorem sqLength_pos (d:Fin 4→ℂ) (h:∃a,d a≠0) : 0<sqLength d := by
  obtain ⟨a,ha⟩:=h
  exact (Complex.normSq_pos.mpr ha).trans_le
    (Finset.single_le_sum (fun b _=>Complex.normSq_nonneg (d b)) (Finset.mem_univ a))

def transverse (d v:Fin 4→ℂ) : Fin 4→ℂ :=
  fun a=>v a-d a*(hermitianPair d v/(sqLength d:ℂ))

def maxwell (d v:Fin 4→ℂ) : Fin 4→ℂ :=
  fun a=>(sqLength d:ℂ)*v a-d a*hermitianPair d v

def maxwellInv (d v:Fin 4→ℂ) : Fin 4→ℂ :=
  fun a=>transverse d v a/(sqLength d:ℂ)

theorem pair_sub (d v w:Fin 4→ℂ) :
    hermitianPair d (fun a=>v a-w a)=hermitianPair d v-hermitianPair d w := by
  simp only [hermitianPair,mul_sub,Finset.sum_sub_distrib]
theorem pair_right_mul (d v:Fin 4→ℂ)(s:ℂ) :
    hermitianPair d (fun a=>v a*s)=hermitianPair d v*s := by
  simp only [hermitianPair,Finset.sum_mul,mul_assoc]

theorem transverse_pair (d v:Fin 4→ℂ) (hd:∃a,d a≠0) :
    hermitianPair d (transverse d v)=0 := by
  have hh:(sqLength d:ℂ)≠0:=by exact_mod_cast (sqLength_pos d hd).ne'
  unfold transverse
  rw [pair_sub,pair_right_mul,pair_self]
  field_simp
  ring

theorem transverse_gradient (d:Fin 4→ℂ)(s:ℂ)(hd:∃a,d a≠0):
    transverse d (fun a=>d a*s)=0 := by
  have hh:(sqLength d:ℂ)≠0:=by exact_mod_cast (sqLength_pos d hd).ne'
  funext a
  simp only [transverse,pair_right_mul,pair_self,Pi.zero_apply]
  field_simp
  ring

theorem transverse_fixed (d v:Fin 4→ℂ) (hv:hermitianPair d v=0) :
    transverse d v=v := by
  funext a
  simp [transverse,hv]

theorem maxwellInv_transverse (d v:Fin 4→ℂ) (hd:∃a,d a≠0) :
    hermitianPair d (maxwellInv d v)=0 := by
  unfold maxwellInv
  simp only [div_eq_mul_inv,pair_right_mul,transverse_pair d v hd,zero_mul]

theorem maxwell_inv_proj (d v:Fin 4→ℂ) (hd:∃a,d a≠0) :
    maxwell d (maxwellInv d v)=transverse d v := by
  have hh:(sqLength d:ℂ)≠0:=by exact_mod_cast (sqLength_pos d hd).ne'
  funext a
  simp only [maxwell,maxwellInv_transverse d v hd,mul_zero,sub_zero,maxwellInv]
  field_simp

end B7ActualDoubledQuadratic
