import B7ActualOldOriginalAPSeamLossUnion432
import B7ActualOldOriginalAGaugeDensityMove432

/-! Same raw A and P laws have different gauge orbits at the seam.
A pure-gauge raw configuration can have original P fundamental seam
plaquette equal to the nontrivial central matrix −1. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open LatticeGap LatticeDag.Periodic B7ActualOldOriginalP
open scoped Matrix Matrix.Norms.L2Operator
variable {n:ℕ}[NeZero n]

def rawPureGauge (s:Site n→SU2):Config n:=fun e=>s e.1*(s (advance e.1 e.2))⁻¹

theorem rawPureGauge_plaquette (s:Site n→SU2)(x:Site n)(μ ν:Fin 4):
    plaquetteGroup (rawPureGauge s) x μ ν=1:=by
  unfold plaquetteGroup rawPureGauge
  simp only [mul_inv_rev,inv_inv]
  rw [show advance (advance x μ) ν=advance (advance x ν) μ by fin_cases μ <;> fin_cases ν <;> simp [advance]]
  group

theorem rawPureGauge_A_density_pos (β:ℝ)(s:Site n→SU2):0<gaugeDensity β (rawPureGauge s):=by
  unfold gaugeDensity
  apply Finset.prod_pos;intro x _
  apply Finset.prod_pos;intro μ _
  apply Finset.prod_pos;intro ν _
  split
  · rw [←plaquette_group_matrix,rawPureGauge_plaquette,show fundamental (1:SU2)=(1:Mat2) by rfl]
    exact mul_pos (Real.exp_pos _) actual_collar_identity_positive
  · norm_num

def badCorner (g:Geometry):Site g.n:=(⟨g.n-1,by have:=g.lower;omega⟩,0,0,0)
def specialGauge (g:Geometry)(x:Site g.n):SU2:=if x=(0,0,0,0) then Magnetic.omega1 else 1

theorem badCorner_wrap (g:Geometry):advance (badCorner g) 0=(0,0,0,0):=by
  unfold badCorner advance
  simp only [if_true,OfNat.ofNat_ne_one,if_false,show (0:Fin 4)≠2 by decide,show (0:Fin 4)≠3 by decide]
  congr 1
  apply Fin.ext
  have hn:g.n>1:=g.lower
  rw [Fin.val_add]
  change (g.n-1+(1%g.n))%g.n=0
  rw [Nat.mod_eq_of_lt hn,show g.n-1+1=g.n by omega,Nat.mod_self]

theorem badCorner_gauge_values (g:Geometry):
    specialGauge g (badCorner g)=1 ∧ specialGauge g (advance (badCorner g) 0)=Magnetic.omega1 ∧
    specialGauge g (advance (badCorner g) 2)=1 ∧
    specialGauge g (advance (advance (badCorner g) 0) 2)=1:=by
  have hn:g.n>1:=g.lower
  rw [badCorner_wrap]
  simp only [specialGauge,if_true]
  constructor
  · have h:badCorner g≠(0,0,0,0):=by
      intro he
      have hh:=congrArg (fun z:Site g.n=>z.1.val) he
      change g.n-1=0 at hh;omega
    simp [h]
  constructor
  · trivial
  constructor
  · have h:advance (badCorner g) 2≠(0,0,0,0):=by
      intro he
      have hh:=congrArg (fun z:Site g.n=>z.1.val) he
      change g.n-1=0 at hh;omega
    simp [h]
  · have h:advance ((0,0,0,0):Site g.n) 2≠(0,0,0,0):=by
      intro he
      have hh:=congrArg (fun z:Site g.n=>z.2.2.1.val) he
      change ((0:Fin g.n)+1).val=0 at hh
      simp at hh;omega
    simp [h]

theorem badCorner_steps (g:Geometry):
    step (badCorner g) 0=Magnetic.omega0 ∧ step (advance (badCorner g) 0) 2=1 ∧
    step (badCorner g) 2=1 ∧ step (advance (badCorner g) 2) 0=Magnetic.omega0:=by
  have hn:g.n>1:=g.lower
  rw [badCorner_wrap]
  simp [step,coord,badCorner,advance,Magnetic.omega,show g.n-1+1=g.n by omega,show 1≠g.n by omega]

theorem specialGauge_magnetic_seam_matrix (g:Geometry):
    plaquette (Magnetic.lift (rawPureGauge (specialGauge g))) (Magnetic.embed (badCorner g)) 0 2=-(1:Mat2):=by
  rw [actual_embedded_plaquette_eq _ _ _ _ (by decide : (0:Fin 4)≠2)]
  simp only [embeddedSeamSign,show (2:Fin 4)≠1 by decide,show (0:Fin 4)≠1 by decide,and_false,false_and,or_false,if_false,one_smul]
  rcases badCorner_gauge_values g with ⟨ha,hb,hc,hd⟩
  rcases badCorner_steps g with ⟨hs0,hs1,hs2,hs3⟩
  have hcomm:advance (advance (badCorner g) 2) 0=advance (advance (badCorner g) 0) 2:=by simp [advance]
  unfold physicalPlaquette
  simp only [seamLink_eq,rawPureGauge,ha,hb,hc,hd,hcomm,hs0,hs1,hs2,hs3,mul_one,one_mul,inv_one]
  simp only [fund_mul,fund_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Magnetic.omega0,Magnetic.omega1,fundamental,XuGap.ActualSU2HaarU01.mat,colorBasis,Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,Fin.sum_univ_two,Matrix.one_apply,Complex.I_sq]
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.specialGauge_magnetic_seam_matrix
