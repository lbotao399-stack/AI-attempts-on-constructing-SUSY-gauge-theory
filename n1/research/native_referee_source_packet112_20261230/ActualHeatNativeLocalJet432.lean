import ActualHeatWilsonJet432
noncomputable section
open Matrix Paper ActualHeatFlatBinding432 ActualHeatWilsonJet432
namespace ActualHeatNativeLocalJet432
variable {N:ℕ+}

def gens (N:ℕ+) : Set (FieldOp N) := {M | ∃ (A:BaseOp N) (C:Color), Matrix.trace C=0 ∧ M=tensor A C}
def null (N:ℕ+) : Submodule ℂ (FieldOp N) := Submodule.span ℂ (gens N)

theorem tensor_null (A:BaseOp N) (C:Color) (h:trace C=0) : tensor A C∈null N :=
 Submodule.subset_span ⟨A,C,h,rfl⟩

def ptr (M:FieldOp N) : BaseOp N := Matrix.of fun p q=>∑ c:Fin 3,M (p.1,p.2,c) (q.1,q.2,c)

def ptrLin (N:ℕ+) : FieldOp N →ₗ[ℂ] BaseOp N where
 toFun:=ptr
 map_add' A B:=by ext p q; simp [ptr,Finset.sum_add_distrib]
 map_smul' c A:=by ext p q; simp [ptr,Finset.mul_sum]

theorem tensor_ptr (A:BaseOp N) (C:Color) (p q:Base N) : ptr (tensor A C) p q=A p q * trace C := by
 simp [ptr,tensor_apply,Matrix.trace,Finset.mul_sum]

theorem null_ptr {M:FieldOp N} (h:M∈null N) : ptr M=0 := by
 have hh : null N≤LinearMap.ker (ptrLin N) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨A,C,hC,rfl⟩
  change ptr (tensor A C)=0
  ext p q
  rw [tensor_ptr,hC,mul_zero]
  rfl
 exact hh h

theorem lift_left_null (A:BaseOp N) {M:FieldOp N} (h:M∈null N) : lift A*M∈null N := by
  change M∈Submodule.span ℂ (gens N) at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨B,C,hC,rfl⟩:=hx
    unfold lift
    rw [tensor_mul,one_mul]
    exact tensor_null _ _ hC
  | zero => simp
  | add x y hx hy ix iy => rw [mul_add]; exact (null N).add_mem ix iy
  | smul c x hx ix => rw [mul_smul_comm]; exact (null N).smul_mem c ix

theorem lift_right_null (A:BaseOp N) {M:FieldOp N} (h:M∈null N) : M*lift A∈null N := by
  change M∈Submodule.span ℂ (gens N) at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨B,C,hC,rfl⟩:=hx
    unfold lift
    rw [tensor_mul,mul_one]
    exact tensor_null _ _ hC
  | zero => simp
  | add x y hx hy ix iy => rw [add_mul]; exact (null N).add_mem ix iy
  | smul c x hx ix => rw [smul_mul_assoc]; exact (null N).smul_mem c ix

theorem real_smul_null (c:ℝ) {M:FieldOp N} (h:M∈null N) : c • M∈null N := by
  have he:c • M=(c:ℂ) • M := by ext p q; simp
  rw [he]; exact (null N).smul_mem _ h

theorem markI_null (cut:Lattice N) (e:Lattice N×Fin 4) (X:Matrix (Fin 2) (Fin 2) ℂ) (i:Fin 4) :
  markI cut e X i∈null N := by
  unfold markI
  split
  · exact tensor_null _ _ (ActualHeatColorTrace432.actual_ad_trace X)
  · exact (null N).zero_mem

theorem star_markI_null (cut:Lattice N) (e:Lattice N×Fin 4) (X:Matrix (Fin 2) (Fin 2) ℂ) (i:Fin 4) :
  star (markI cut e X i)∈null N := by
  unfold markI
  split
  · unfold mark
    rw [tensor_star]
    apply tensor_null
    change trace (Paper.ad X)ᴴ=0
    rw [trace_conjTranspose,ActualHeatColorTrace432.actual_ad_trace,star_zero]
  · rw [star_zero]; exact (null N).zero_mem

theorem actual_HJet_null (cut:Lattice N) (e:Lattice N×Fin 4) (X:Matrix (Fin 2) (Fin 2) ℂ) :
  HJet cut e X∈null N := by
  unfold HJet wilsonJet
  rw [actual_spin_lift]
  apply lift_left_null
  apply (null N).sum_mem
  intro i _
  apply (null N).add_mem
  · apply real_smul_null
    exact (null N).add_mem (markI_null cut e X i) (star_markI_null cut e X i)
  · rw [actual_spin_lift]
    apply lift_left_null
    apply real_smul_null
    exact (null N).sub_mem (markI_null cut e X i) (star_markI_null cut e X i)

def powJet (H D:FieldOp N) : ℕ→FieldOp N
 | 0=>0
 | n+1=>powJet H D n * H + H^n * D

theorem lift_pow (A:BaseOp N) (n:ℕ) : (lift A)^n=lift (A^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero,lift_one]
  | succ n ih => rw [pow_succ,ih,←lift_mul,pow_succ]

theorem powJet_null (A:BaseOp N) {D:FieldOp N} (h:D∈null N) (n:ℕ) : powJet (lift A) D n∈null N := by
  induction n with
  | zero => exact (null N).zero_mem
  | succ n ih =>
    rw [powJet,lift_pow]
    exact (null N).add_mem (lift_right_null A ih) (lift_left_null _ h)

theorem epow {F:ℝ→FieldOp N} {D:FieldOp N} (h:EDeriv F D) (n:ℕ) :
  EDeriv (fun t=>(F t)^n) (powJet (F 0) D n) := by
  induction n with
  | zero => simpa only [pow_zero,powJet] using econst (1:FieldOp N)
  | succ n ih => simpa only [pow_succ,powJet] using emul ih h

/-- Actual projected local color trace has zero first derivative for
EVERY monomial in the exact author's AP flat H, before spatial sums. -/
theorem actual_local_power_stationary (cut:Lattice N) (e:Lattice N×Fin 4) (f:ℝ→SU2)
  (X:Matrix (Fin 2) (Fin 2) ℂ) (h0:f 0=1)
  (hX:∀ a b,HasDerivAt (fun t=>(f t).val a b) (X a b) 0)
  (n:ℕ) (p q:Base N) :
  HasDerivAt (fun t=>ptr ((hermitianWilson cut (rawCurve e f t))^n) p q) 0 0 := by
  have hd:=epow (actual_H_deriv cut e f X h0 hX) n
  rw [rawCurve_zero e f h0,actual_flat_H] at hd
  have hz:=null_ptr (powJet_null (baseH cut) (actual_HJet_null cut e X) n)
  have hs:=HasDerivAt.fun_sum (u:=Finset.univ) (fun c (_:c∈Finset.univ)=>hd (p.1,p.2,c) (q.1,q.2,c))
  change HasDerivAt (fun t=>ptr ((hermitianWilson cut (rawCurve e f t))^n) p q)
      (ptr (powJet (lift (baseH cut)) (HJet cut e X) n) p q) 0 at hs
  rw [hz] at hs
  exact hs

theorem actual_local_polynomial_stationary (cut:Lattice N) (e:Lattice N×Fin 4) (f:ℝ→SU2)
  (X:Matrix (Fin 2) (Fin 2) ℂ) (h0:f 0=1)
  (hX:∀ a b,HasDerivAt (fun t=>(f t).val a b) (X a b) 0)
  (m:ℕ) (coeff:ℕ→ℂ) (p q:Base N) :
  HasDerivAt (fun t=>∑ n∈Finset.range m,coeff n * ptr ((hermitianWilson cut (rawCurve e f t))^n) p q) 0 0 := by
  have h:=HasDerivAt.fun_sum (u:=Finset.range m) (fun n _=>
    (actual_local_power_stationary cut e f X h0 hX n p q).const_mul (coeff n))
  simpa using h

#print axioms tensor_null
#print axioms tensor_ptr
#print axioms null_ptr
#print axioms lift_left_null
#print axioms lift_right_null
#print axioms actual_HJet_null
#print axioms lift_pow
#print axioms powJet_null
#print axioms epow
#print axioms actual_local_power_stationary
#print axioms actual_local_polynomial_stationary
end ActualHeatNativeLocalJet432
