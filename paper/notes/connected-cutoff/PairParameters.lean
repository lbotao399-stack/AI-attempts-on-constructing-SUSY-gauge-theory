import ColourPair
import MinorReading

/-! # A separately variable source for each chiral colour pair -/
set_option maxHeartbeats 700000
namespace Paper.Occupied
open Matrix ConnectedCutoff
noncomputable section
variable {ι n : Type} [Fintype n] [DecidableEq n] [DecidableEq ι]

def pairedSource (e : ι × Bool ≃ n) (s : ι → ℂ) : Matrix n n ℂ :=
  pairing e * diagonal (fun i => s (e.symm i).1)

theorem pairedSource_skew (e : ι × Bool ≃ n) (s : ι → ℂ) :
    (pairedSource e s)ᵀ = -(pairedSource e s) := by
  ext p q
  obtain ⟨⟨i,b⟩,rfl⟩ := e.surjective p
  obtain ⟨⟨j,c⟩,rfl⟩ := e.surjective q
  by_cases h : i = j
  · subst j
    cases b <;> cases c <;> simp [pairedSource,pairing]
  · simp [pairedSource,pairing,h,Ne.symm h]

theorem pairedSource_update (e : ι × Bool ≃ n) (s : ι → ℂ) (p : ι) (z : ℂ) :
    pairedSource e (Function.update s p z) =
      pairedSource e (Function.update s p 0) +
        z • orientedPair (e (p,false)) (e (p,true)) := by
  ext x y
  obtain ⟨⟨i,b⟩,rfl⟩ := e.surjective x
  obtain ⟨⟨j,c⟩,rfl⟩ := e.surjective y
  by_cases h : j = p
  · subst j
    by_cases h' : i = p
    · subst i
      cases b <;> cases c <;>
        simp [pairedSource,pairing,orientedPair]
    · simp [pairedSource,pairing,orientedPair,h',Ne.symm h']
  · simp [pairedSource,orientedPair,h,Ne.symm h]

theorem pairedSource_gaussian (e : ι × Bool ≃ n) (s : ι → ℂ) (p : ι) (z : ℂ) :
    gaussianOn (pairedSource e (Function.update s p z)) =
      gaussianOn (pairedSource e (Function.update s p 0)) *
        (1 + z • (gen (e (p,false)) * gen (e (p,true)))) := by
  rw [pairedSource_update,gaussian_add]
  congr 1
  let a := e (p,false)
  let b := e (p,true)
  have h := form_body (z • orientedPair a b)
  rw [chargeForm_smul,orientedPair_form] at h
  have sq : (z • (gen a * gen b)) * (z • (gen a * gen b)) = 0 := by
    rw [smul_mul_smul_comm,mul_assoc,← mul_assoc (gen b),gen_swap b a,neg_mul,mul_neg,
      mul_assoc,gen_sq,mul_zero,mul_zero,neg_zero,smul_zero]
  change grassExp (form (z • orientedPair a b)) = _
  rw [chargeForm_smul,orientedPair_form,← exp_extend h (K:=Fintype.card n+2) (by omega),
    Finset.sum_range_succ',Finset.sum_range_succ']
  rw [Finset.sum_eq_zero fun k _ => by rw [pow_succ,pow_succ,mul_assoc,sq,mul_zero,smul_zero]]
  simp [a,b,add_comm]

end
end Paper.Occupied
