import ShearPair
import ShearSupport
import AxialSelection

/-! # Removing the auxiliary field in a separated product of chiral bilinears -/
set_option maxHeartbeats 750000
set_option maxRecDepth 5000
namespace Paper.Occupied
open Matrix Complex
noncomputable section
variable {N : ℕ+}

theorem shear_word (B : FieldOp N) (V : GaugeField (N*2))
    (v : List (Lattice N × Bool)) (hd : (v.map Prod.fst).Nodup) (R : Grassmann N) :
    berezinOn (gaussianOn (fromBlocks (-onSpin (N:=N) chargeConj) 0 0 B) *
      (subst second R * subst shear (subst first
        (v.map fun p => plainBilinear p.1 p.2).prod))) =
    berezinOn (gaussianOn (fromBlocks (-onSpin (N:=N) chargeConj) 0 0 B) *
      subst second (R * (v.map fun p => latticeField p.1 V (.bilinear p.2)).prod)) := by
  induction v using List.reverseRecOn generalizing R with
  | nil => simp
  | append_singleton v p ih =>
    simp only [List.map_append,List.map_singleton,List.nodup_append] at hd
    have hx : ∀ q ∈ v, q.1 ≠ p.1 := fun q hq =>
      hd.2.2 q.1 (List.mem_map.mpr ⟨q,hq,rfl⟩) p.1 (List.mem_singleton_self _)
    have h := shear_pair B p.1 p.2 V _ (shear_support v R p.1 hx)
    simp only [List.map_append,List.map_singleton,List.prod_append,List.prod_singleton]
    rw [map_mul (subst first),map_mul (subst shear),← mul_assoc (subst second R),h,
      mul_assoc (subst second R),shear_commute p.1 p.2 V,← mul_assoc (subst second R),
      ← map_mul (subst second),ih hd.1,mul_assoc R,← physical_bilinear_commute p.1 p.2 V]

theorem fiber_word :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (cut : Lattice N) (U : GaugeField N) (V : GaugeField (N*2))
      (v : List (Lattice N × Bool)), (v.map Prod.fst).Nodup →
      fiber cut U (v.map fun p => plainBilinear p.1 p.2).prod =
        c * berezin (gaussian (onSpin chargeConj * overlap cut U) *
          (v.map fun p => latticeField p.1 V (.bilinear p.2)).prod) := by
  refine ⟨_,gaussian_ne (field_unit (N:=N)) charge_transpose,fun cut U V v hd => ?_⟩
  have e := shear_word (onSpin chargeConj * overlap cut U) V v hd 1
  rw [map_one,one_mul,one_mul] at e
  rw [fiber_apply,← berezin_change (shear_kernel cut U) shear_det,e]
  exact second_integral _ _ _

theorem physical_axial_selection (cut : Lattice N) (U : GaugeField N)
    (h : Regular U) (V : GaugeField (N*2))
    (v : List (Lattice N × Bool)) (hd : (v.map Prod.fst).Nodup)
    (hne : latticeIndex cut U ≠ 2 * (v.map fun p => (if p.2 then 1 else -1 : ℂ)).sum) :
    berezin (gaussian (onSpin chargeConj * overlap cut U) *
      (v.map fun p => latticeField p.1 V (.bilinear p.2)).prod) = 0 := by
  obtain ⟨c,hc,he⟩ := fiber_word (N:=N)
  exact (mul_eq_zero.mp ((he cut U V v hd).symm.trans
    (axial_product_zero cut U h v hne))).resolve_left hc

theorem quarter_word (v : List (Lattice N × Bool)) :
    subst (diagonal quarter) (v.map fun p => plainBilinear p.1 p.2).prod =
      ((-1 : ℂ)^v.length) • (v.map fun p => plainBilinear p.1 p.2).prod := by
  induction v with
  | nil => simp
  | cons p v ih =>
    rw [List.map_cons,List.prod_cons,map_mul,quarter_bilinear,ih,neg_mul,
      mul_smul_comm,List.length_cons,pow_succ,mul_neg_one,neg_smul]

theorem physical_odd_bilinears (cut : Lattice N) (U : GaugeField N)
    (h : Regular U) {k : ℤ} (hk : latticeIndex cut U = 4*k) (V : GaugeField (N*2))
    (v : List (Lattice N × Bool)) (hd : (v.map Prod.fst).Nodup) (ho : Odd v.length) :
    berezin (gaussian (onSpin chargeConj * overlap cut U) *
      (v.map fun p => latticeField p.1 V (.bilinear p.2)).prod) = 0 := by
  obtain ⟨c,hc,he⟩ := fiber_word (N:=N)
  have hz := fiber_rotation cut U h (Real.pi/2) (v.map fun p => plainBilinear p.1 p.2).prod
  rw [site_quarter,hk,show Complex.exp (I*((Real.pi/2:ℝ):ℂ)*(4*k))=1 by
    rw [show I*((Real.pi/2:ℝ):ℂ)*(4*k)=k*(2*Real.pi*I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I k,quarter_word,ho.neg_one_pow,neg_one_smul,
    map_neg,one_mul,he cut U V v hd] at hz
  refine (mul_eq_zero.mp (show c * _ = 0 from ?_)).resolve_left hc
  linear_combination (-1/2:ℂ)*hz

end
end Paper.Occupied
