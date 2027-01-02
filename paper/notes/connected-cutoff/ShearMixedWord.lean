import ShearSpinWord
import SigmaSites

/-! # Separated spin generators and arbitrary chiral spectator pairs

Products retain the input order, the sign of each chiral pair and the
subtraction in each target bilinear. No inverse overlap is used. -/
set_option maxRecDepth 5000
set_option maxHeartbeats 600000
namespace Paper.Occupied
open Matrix
noncomputable section
variable {N : ℕ+}

theorem shear_mixed_support (w : List (Component N)) (v : List (Lattice N × Bool))
    (R : Grassmann N) (x : Lattice N) (hx : ∀ p ∈ w, p.1 ≠ x) (hv : ∀ q ∈ v, q.1 ≠ x)
    (α : Fin 4) (a : Fin 3) :
    deriv (Sum.inl (x,α,a)) (subst second R * subst shear
      (subst first (word w * (v.map fun p => plainBilinear p.1 p.2).prod))) = 0 := by
  induction v using List.reverseRecOn with
  | nil =>
    rw [List.map_nil,List.prod_nil,mul_one]
    exact shear_spin_support w R x hx α a
  | append_singleton v p ih =>
    rw [List.map_append,List.map_singleton,List.prod_append,List.prod_singleton,
      ← mul_assoc (word w),map_mul (subst first),map_mul (subst shear),← mul_assoc]
    exact shear_append_bilinear (hv p (by simp)) p.2 α a
      (ih (fun q hq => hv q (List.mem_append_left _ hq)))

theorem shear_mixed_word (B : FieldOp N) (V : GaugeField (N*2))
    (w : List (Component N)) (hw : (w.map Prod.fst).Nodup)
    (v : List (Lattice N × Bool)) (hv : (v.map Prod.fst).Nodup)
    (hs : List.Disjoint (w.map Prod.fst) (v.map Prod.fst)) (R : Grassmann N) :
    berezinOn (gaussianOn (fromBlocks (-onSpin (N:=N) chargeConj) 0 0 B) *
      (subst second R * subst shear
        (subst first (word w * (v.map fun p => plainBilinear p.1 p.2).prod)))) =
    berezinOn (gaussianOn (fromBlocks (-onSpin (N:=N) chargeConj) 0 0 B) *
      subst second (R * (word w * (v.map fun p => latticeField p.1 V (.bilinear p.2)).prod))) := by
  induction v using List.reverseRecOn generalizing R with
  | nil =>
    have he := shear_spin_word B w hw R 1
    rw [map_one,mul_one,mul_one] at he
    simpa only [List.map_nil,List.prod_nil,mul_one] using he
  | append_singleton v p ih =>
    simp only [List.map_append,List.map_singleton,List.nodup_append] at hv hs
    have hx : ∀ q ∈ w, q.1 ≠ p.1 := fun q hq e =>
      hs (List.mem_map.mpr ⟨q,hq,e⟩) (List.mem_append_right _ (List.mem_singleton_self _))
    have hy : ∀ q ∈ v, q.1 ≠ p.1 := fun q hq =>
      hv.2.2 q.1 (List.mem_map.mpr ⟨q,hq,rfl⟩) p.1 (List.mem_singleton_self _)
    have hs' : List.Disjoint (w.map Prod.fst) (v.map Prod.fst) :=
      fun _ h₁ h₂ => hs h₁ (List.mem_append_left _ h₂)
    have he := shear_pair B p.1 p.2 V _ (shear_mixed_support w v R p.1 hx hy)
    simp only [List.map_append,List.map_singleton,List.prod_append,List.prod_singleton]
    rw [← mul_assoc (word w),map_mul (subst first),map_mul (subst shear),
      ← mul_assoc (subst second R),he,mul_assoc (subst second R),shear_commute p.1 p.2 V,
      ← mul_assoc (subst second R),← map_mul (subst second),ih hv.1 hs',
      mul_assoc R,← physical_bilinear_commute p.1 p.2 V,mul_assoc (word w)]

variable (cut : Lattice N) (U : GaugeField N)

theorem fiber_mixed_word (V : GaugeField (N*2))
    (w : List (Component N)) (hw : (w.map Prod.fst).Nodup)
    (v : List (Lattice N × Bool)) (hv : (v.map Prod.fst).Nodup)
    (hs : List.Disjoint (w.map Prod.fst) (v.map Prod.fst)) :
    fiber cut U (word w * (v.map fun p => plainBilinear p.1 p.2).prod) =
      body (partialIntegral (subst first (gaussianOn (-onSpin (N:=N) chargeConj)))) *
        berezin (gaussian (onSpin chargeConj * overlap cut U) *
          (word w * (v.map fun p => latticeField p.1 V (.bilinear p.2)).prod)) := by
  have e := shear_mixed_word (onSpin chargeConj * overlap cut U) V w hw v hv hs 1
  rw [map_one,one_mul,one_mul] at e
  rw [fiber_apply,← berezin_change (shear_kernel cut U) shear_det,e]
  exact second_integral _ _ _

theorem physical_mixed_word (hu : Regular U) (V : GaugeField (N*2))
    (w : List (Component N)) (hw : (w.map Prod.fst).Nodup)
    (v : List (Lattice N × Bool)) (hv : (v.map Prod.fst).Nodup)
    (hs : List.Disjoint (w.map Prod.fst) (v.map Prod.fst)) :
    fiber cut U (word w * (v.map fun p => plainBilinear p.1 p.2).prod) / sigmaConstant N =
      amplitude cut U (word w * (v.map fun p => latticeField p.1 V (.bilinear p.2)).prod) := by
  rw [div_eq_iff sigmaConstant_ne,fiber_mixed_word cut U V w hw v hv hs,
    ← physical_reading cut U hu,sigmaConstant]
  ring

theorem signedPair_list (v : List (Lattice N × Bool)) :
    (v.map signedPair).prod = ((1/2:ℂ)^v.length) • (v.map fun p => plainBilinear p.1 p.2).prod := by
  induction v with
  | nil => simp
  | cons p v ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,ih,
      show signedPair p = _ from signedPair_eq p.1 p.2,smul_mul_smul_comm,List.length_cons,pow_succ']

theorem physical_spin_signed (hu : Regular U) (V : GaugeField (N*2))
    (w : List (Component N)) (hw : (w.map Prod.fst).Nodup)
    (v : List (Lattice N × Bool)) (hv : (v.map Prod.fst).Nodup)
    (hs : List.Disjoint (w.map Prod.fst) (v.map Prod.fst)) :
    amplitude cut U (word w * (v.map fun p => latticeField p.1 V (.bilinear p.2)).prod) =
      2^v.length * (fiber cut U (word w * (v.map signedPair).prod) / sigmaConstant N) := by
  rw [← physical_mixed_word cut U hu V w hw v hv hs,signedPair_list,mul_smul_comm,map_smul,
    smul_eq_mul,mul_div_assoc,← mul_assoc,← mul_pow,show (2:ℂ)*(1/2) = 1 by norm_num,
    one_pow,one_mul]

theorem physical_spin_signed_ofFn (hu : Regular U) (V : GaugeField (N*2))
    (w : List (Component N)) (hw : (w.map Prod.fst).Nodup)
    {j : ℕ} (v : Fin j → Lattice N × Bool) (hv : Function.Injective fun i => (v i).1)
    (hs : ∀ p ∈ w, ∀ i, p.1 ≠ (v i).1) :
    amplitude cut U (word w * (List.ofFn fun i => latticeField (v i).1 V (.bilinear (v i).2)).prod) =
      2^j * (fiber cut U (word w * (List.ofFn fun i => signedPair (v i)).prod) / sigmaConstant N) := by
  have hn : ((List.ofFn v).map Prod.fst).Nodup := by
    rw [List.map_ofFn]
    exact List.nodup_ofFn_ofInjective hv
  have hd : List.Disjoint (w.map Prod.fst) ((List.ofFn v).map Prod.fst) := by
    intro x hx hy
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    rw [List.map_ofFn] at hy
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hy
    exact hs p hp i hi.symm
  simpa only [List.map_ofFn,Function.comp_def,List.length_ofFn] using
    physical_spin_signed cut U hu V w hw (List.ofFn v) hn hd

end
end Paper.Occupied
