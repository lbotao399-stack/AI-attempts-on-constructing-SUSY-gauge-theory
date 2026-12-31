import MarkedProduct.Single

/-! Only the even response is compared at short distances. This test requires neither the antisymmetric factor nor a limiting change of basis. -/

noncomputable section

open Filter Topology Set Function
open MeasureTheory
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap
open GoT GoT.Theory LatticeGap LatticeDag.BoundsSplit LatticeDag.NameList
open LatticeDag.FieldNodes LatticeDag.Decay LatticeDag.Charges
open SparseRunning ChargedWave

namespace MarkedProduct

variable {tr : Trajectory} {R : Renormalization tr} {n : Names} {f g : Test}
  {h a b K η : ℝ} {l : Chart} {r : Rates} {P : Programme}

def Short (R : Renormalization tr) (n : Names) (f g : Test) (h : ℝ)
    (l : Chart) (K η : ℝ) : Prop :=
  Along fun m i N => ‖(finite R n f g h l m i N).plus - K‖ ≤ η * K

theorem pair_of_product (t : TimeOrdered ![f,g]) (p : 0 < h) (pos : 0 < K) (u : η < 1)
    (e : l.tier = tier a h r.L)
    (y : Along (Realized r l)) (v : Short P.R n f g h l K η) : Pair P n := by
  apply pair_of_single
  apply single_source (B := (1+η)*K) t p (mul_pos (sub_pos.mpr u) pos) e y
  exact Along.mono v fun _ _ _ => modulus_band pos

def Input (R : Renormalization tr) (n : Names) : Prop :=
  ∀ f g : Test, TimeOrdered ![f,g] →
    (∀ x ∈ tsupport f, ‖x‖ < 1) → (∀ x ∈ tsupport g, ‖x‖ < 1) →
    ∀ I : ℝ, 0 < I → profileValue f g = I →
      ∃ (r : Rates) (l : Chart) (a₀ mesh h η : ℝ),
        0 < a₀ ∧ 0 < mesh ∧ 0 < h ∧ η < 1 ∧
        l.tier = tier a₀ h r.L ∧ Along (Realized r l) ∧
        Short R n f g h l (2 * coeff a₀ mesh I) η

theorem pair (v : Input P.R n) : Pair P n := by
  obtain ⟨f',g',t,p,q,I,hI,d⟩ := positive_profile
  obtain ⟨r',l',a₀,mesh,h',η',x,y,z,u,e,w,o⟩ := v f' g' t p q I hI d
  exact pair_of_product t z (mul_pos zero_lt_two (coeff_pos x y hI)) u e w o

end MarkedProduct

#print axioms MarkedProduct.pair_of_product
#print axioms MarkedProduct.pair
