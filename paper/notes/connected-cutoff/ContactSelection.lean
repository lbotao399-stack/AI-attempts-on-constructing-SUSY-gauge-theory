import ColourWord
import ShearWord

/-! # Index selection with every coincident insertion retained -/
set_option maxHeartbeats 600000
namespace Paper.Occupied
open Matrix Complex
noncomputable section
variable {N : ℕ+}

theorem signedPair_product {j : ℕ} (v : Fin j → Lattice N × Bool) :
    (List.ofFn fun i => signedPair (v i)).prod =
      ((1/2:ℂ)^j) • (List.ofFn fun i => plainBilinear (v i).1 (v i).2).prod := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.ofFn_succ,List.ofFn_succ,List.prod_cons,List.prod_cons,
      ih (fun i => v i.succ),(show signedPair (v 0) = _ from signedPair_eq (v 0).1 (v 0).2),smul_mul_smul_comm,pow_succ']

variable (cut : Lattice N) (U : GaugeField N) (h : Regular U)
include h

theorem physical_contact_selection {j : ℕ} (v : Fin j → Lattice N × Bool)
    (hne : latticeIndex cut U ≠ 2 * ∑ i, (if (v i).2 then 1 else -1 : ℂ)) :
    berezin (gaussian (onSpin chargeConj * overlap cut U) * physicalContact v) = 0 := by
  obtain ⟨c,hc,he⟩ := fiber_contact (N:=N)
  refine (mul_eq_zero.mp (show c * _ = 0 from ?_)).resolve_left hc
  rw [← (he cut U).2 v,signedPair_product,map_smul,
    axial_ordered_zero cut U h (fun i => (v i).1) (fun i => (v i).2) hne,smul_zero]

theorem physical_contact_odd {k : ℤ} (hk : latticeIndex cut U = 4*k)
    {j : ℕ} (v : Fin j → Lattice N × Bool) (ho : Odd j) :
    berezin (gaussian (onSpin chargeConj * overlap cut U) * physicalContact v) = 0 := by
  obtain ⟨c,hc,he⟩ := fiber_contact (N:=N)
  have hq := quarter_word (List.ofFn v)
  simp only [List.length_ofFn,List.map_ofFn,Function.comp_def,ho.neg_one_pow,neg_one_smul] at hq
  have hz := fiber_rotation cut U h (Real.pi/2) (List.ofFn fun i => signedPair (v i)).prod
  have hs : subst (diagonal quarter) (List.ofFn fun i => signedPair (v i)).prod =
      -(List.ofFn fun i => signedPair (v i)).prod := by
    rw [signedPair_product,map_smul,hq,smul_neg]
  rw [site_quarter,hk,show Complex.exp (I*((Real.pi/2:ℝ):ℂ)*(4*k))=1 by
    rw [show I*((Real.pi/2:ℝ):ℂ)*(4*k)=k*(2*Real.pi*I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I k,hs,map_neg,one_mul,(he cut U).2 v] at hz
  refine (mul_eq_zero.mp (show c * _ = 0 from ?_)).resolve_left hc
  linear_combination (-1/2:ℂ)*hz

end
end Paper.Occupied
