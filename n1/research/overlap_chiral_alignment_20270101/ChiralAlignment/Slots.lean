import ChiralAlignment.Raw

/-! The two real skew blocks of the bare mass insertion and its time reflection. Reverse the product before passing to odd generators. -/

noncomputable section

open Filter Topology Set Function
open Complex Matrix LatticeGap LatticeGap.Xi LatticeDag.Symmetry
open MassScalar XuGap.ActualFiniteSU2OverlapU01
namespace ChiralAlignment

def upper (a : Fin 3) := slot a 1 * slot a 0 - slot a 0 * slot a 1

def lower (a : Fin 3) := slot a 2 * slot a 3 - slot a 3 * slot a 2

theorem pair_upper (a : Fin 3) : MassScalar.pair form (slot a) = upper a := by
  unfold MassScalar.pair
  norm_num [form_table,skew,GaussianInt.toComplex_def,Fin.sum_univ_succ,upper]
  abel

theorem swap01 (a : Fin 3) :
    LatticeDag.Symmetry.refl (0-1) (slot a 0) = -slot a 3 ∧
      LatticeDag.Symmetry.refl (0-1) (slot a 1) = slot a 2 := by
  rw [show (0-1 : Fin 4) = 3 from rfl]
  have time : gammaSpin 3 = !![0,0,1,0;0,0,0,1;1,0,0,0;0,1,0,0] := rfl
  simp only [slot,refl_ι]
  norm_num [reflFactor,phase,LatticeDag.Symmetry.sign,chargeSpin,time,spinJ,gradingSpin,
    Matrix.mul_apply,Fin.sum_univ_succ]
  rfl

theorem reflected_pair (a : Fin 3) :
    LatticeDag.Symmetry.refl (0-1) (upper a) = lower a := by
  obtain ⟨u,v⟩ := swap01 a
  rw [upper,map_sub,refl_mul,refl_mul,u,v,lower,neg_mul,mul_neg]
  abel

theorem raw_pair :
    plusRaw = (1/2:ℂ) • ∑ a, upper a ∧
    LatticeDag.Symmetry.refl (0-1) plusRaw = (1/2:ℂ) • ∑ a, lower a := by
  rw [form_sum]
  simp only [pair_upper,map_smulₛₗ,map_sum,reflected_pair,map_div₀,map_one,map_ofNat,and_self]

end ChiralAlignment

#print axioms ChiralAlignment.pair_upper
#print axioms ChiralAlignment.swap01
#print axioms ChiralAlignment.reflected_pair
#print axioms ChiralAlignment.raw_pair
