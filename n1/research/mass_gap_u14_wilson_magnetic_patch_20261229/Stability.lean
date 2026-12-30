import WilsonPatch.KernelFrame

/-!
# Uniform stability of the normalized four-column read for bounded profiles
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
open scoped ComplexConjugate
variable {n m k : ℕ}

variable {u v w z u' v' w' z' : Fields n} {t : ℝ} {f g : Site n → ℝ}

structure Close (t : ℝ) (u v : Fields n) : Prop where
  first : ‖u‖ = 1
  second : ‖v‖ = 1
  near : ‖u-v‖ ≤ t

theorem partner_close (h : Close t u v) : Close t (gridJ physicalJ u) (gridJ physicalJ v) :=
  ⟨(fieldJ_norm _).trans h.first,(fieldJ_norm _).trans h.second,j_close h.near⟩

theorem entry_close (a : unitTest f) (p : Close t u u') (q : Close t v v') :
    ‖coeff f (asSite u) (asSite v) - coeff f (asSite u') (asSite v')‖ ≤ 2*t := by
  have b := coefficient_bound a (u-u') v
  have d := coefficient_bound a u' (v-v')
  rw [map_sub,coeff_sub_left,q.first,mul_one] at b
  rw [map_sub,coeff_sub_right,p.second,one_mul] at d
  exact (norm_sub_le_norm_sub_add_norm_sub _ (coeff f (asSite u') (asSite v)) _).trans
    ((add_le_add (b.trans p.near) (d.trans q.near)).trans_eq (by ring))

theorem form_close (a : unitTest f) (p : Close t u u') (q : Close t v v') :
    ‖pairForm f u v - pairForm f u' v'‖ ≤ 2*t := by
  have b := form_bound a (u-u') v
  have d := form_bound a (v-v') u'
  rw [form_sub,q.first,mul_one] at b
  rw [form_sub,p.second,mul_one,form_skew f v u',form_skew f v' u',
    neg_sub_neg,norm_sub_rev] at d
  exact (norm_sub_le_norm_sub_add_norm_sub _ (pairForm f u' v) _).trans
    ((add_le_add (b.trans p.near) (d.trans q.near)).trans_eq (by ring))

theorem product_close (a : unitTest f) (b : unitTest g)
    (p : Close t u u') (q : Close t v v') (r : Close t w w') (s : Close t z z') :
    ‖pairForm f u v * pairForm g w z - pairForm f u' v' * pairForm g w' z'‖ ≤ 4*t := by
  have i := form_bound a u' v'
  have j := form_bound b w z
  rw [p.second,q.second,one_mul] at i
  rw [r.first,s.first,one_mul] at j
  rw [show pairForm f u v * pairForm g w z - pairForm f u' v' * pairForm g w' z' =
       (pairForm f u v - pairForm f u' v') * pairForm g w z +
       pairForm f u' v' * (pairForm g w z - pairForm g w' z') by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact (add_le_add ((mul_le_of_le_one_right (norm_nonneg _) j).trans (form_close a p q))
    ((mul_le_of_le_one_left (norm_nonneg _) i).trans (form_close b r s))).trans_eq (by ring)

def read (f g : Site n → ℝ) (u v : Fields n) :=
  slotPair f g (asSite u) (asSite (gridJ physicalJ u))
    (asSite v) (asSite (gridJ physicalJ v))

theorem read_close (a : unitTest f) (b : unitTest g)
    (p : Close t u u') (q : Close t v v') (hu : u ∈ physicalPlus n)
    (hv : v ∈ physicalPlus n) (hu' : u' ∈ physicalPlus n) (hv' : v' ∈ physicalPlus n) :
    ‖read f g u v - read f g u' v'‖ ≤ 24*t := by
  have r := partner_close p
  have s := partner_close q
  rw [read,read,←creation_exact f g hu hv,←creation_exact f g hu' hv']
  exact (six_changes (product_close a b p r q s) (product_close a b q s p r)
    (product_close a b p q r s) (product_close a b r s p q)
    (product_close a b p s r q) (product_close a b r q p s)).trans_eq (by ring)

#print axioms XuGap.MagneticGrid.WilsonPatch.Close
#print axioms XuGap.MagneticGrid.WilsonPatch.partner_close
#print axioms XuGap.MagneticGrid.WilsonPatch.entry_close
#print axioms XuGap.MagneticGrid.WilsonPatch.form_close
#print axioms XuGap.MagneticGrid.WilsonPatch.product_close
#print axioms XuGap.MagneticGrid.WilsonPatch.read
#print axioms XuGap.MagneticGrid.WilsonPatch.read_close

end XuGap.MagneticGrid.WilsonPatch
