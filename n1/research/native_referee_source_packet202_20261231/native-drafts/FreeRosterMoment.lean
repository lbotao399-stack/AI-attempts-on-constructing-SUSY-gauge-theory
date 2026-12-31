import FreeInsertionSector
import Mathlib.MeasureTheory.Integral.Pi

/-! Literal removal moment for a finite creator/annihilator roster.
Each independent physical mode contributes exactly one engineering
weight minus one in the squared removal bound. The selected-coordinate
heat factor supplies the final +one per removed constituent. -/
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate
open LatticeGap
namespace LinearJets.RadialGaussian

def atomMomentConst(a:Factor):ℝ:=
  match a.1 with
  | .curv ds _ _=>9*32*dampConstant(2*ds.length+1)
  | .gluino ds _=>12*2*dampConstant(2*ds.length)

theorem atomMomentConst_nonneg(a:Factor):0≤atomMomentConst a:=by
  rcases a with ⟨(⟨ds,ρ,σ⟩|⟨ds,α⟩),c⟩<;>
    unfold atomMomentConst dampConstant <;> positivity

theorem spatialPhase_norm(p:P3)(x:E4):‖spatialPhase p x‖=1:=by
  simp[spatialPhase,Complex.norm_exp]

def weightedEvenAtom(β:ℝ)(a:Factor)(x:E4)(star:Bool):ℝ:=
  ∫ p:EvenMode,‖(if star then evenStarInsertionWave else evenInsertionWave)a x p‖^2*
    Real.exp(-β*energy p.1)/energy p.1∂evenModeMeasure

def weightedOddAtom(β:ℝ)(a:Factor)(x:E4)(star:Bool):ℝ:=
  ∫ p:OddMode,‖(if star then oddStarInsertionWave else oddInsertionWave)a x p‖^2*
    Real.exp(-β*energy p.1)/energy p.1∂oddModeMeasure

theorem weightedEvenAtom_bound(β:ℝ)(hβ:0<β)(a:Factor)(x:E4)(star:Bool)(ha:isOdd a=false):
    weightedEvenAtom β a x star≤atomMomentConst a/β^(a.1.weight-1):=by
  rcases a with ⟨(⟨ds,ρ,σ⟩|⟨ds,α⟩),c⟩
  · cases star
    all_goals
      unfold weightedEvenAtom atomMomentConst
      simp only[Bool.false_eq_true,if_false,if_true,evenInsertionWave,evenStarInsertionWave,norm_mul,
        spatialPhase_norm,mul_one,LatticeDag.Symmetry.sign_norm,one_mul]
      exact evenWave_weighted_bound ds ρ σ c β hβ
  · simp[isOdd] at ha

theorem weightedOddAtom_bound(β:ℝ)(hβ:0<β)(a:Factor)(x:E4)(star:Bool)(ha:isOdd a=true):
    weightedOddAtom β a x star≤atomMomentConst a/β^(a.1.weight-1):=by
  rcases a with ⟨(⟨ds,ρ,σ⟩|⟨ds,α⟩),c⟩
  · simp[isOdd] at ha
  · cases star
    · unfold weightedOddAtom atomMomentConst
      simp[oddInsertionWave,spatialPhase_norm,norm_mul,Letter.weight]
      exact oddWave_weighted_bound ds α c β hβ
    · unfold weightedOddAtom atomMomentConst
      -- literal old reflectionSpin has one signed entry in each row,
      -- so the norm is the corresponding unreflected coordinate.
      fin_cases α <;>
        simp[oddStarInsertionWave,reflectionSpin_explicit,Fin.sum_univ_four,
          LatticeDag.Symmetry.sign_norm,oddInsertionWave,spatialPhase_norm,norm_mul,
          Letter.weight] <;>
        exact oddWave_weighted_bound ds _ c β hβ

/-- Product factorization of the literal finite removal moment. The
zero-energy set is null, but inverse/product identity also holds
under totalized field division. -/
theorem removalMoment_factor(β:ℝ)(l:List Factor)(x:E4)(star:Bool):
    removalMoment β(rosterMode l x star)=
      (∏ i:Fin(evenRoster l).length,
        weightedEvenAtom β((evenRoster l).get i)x star)*
      (∏ j:Fin(oddRoster l).length,
        weightedOddAtom β((oddRoster l).get j)x star):=by
  unfold removalMoment rosterMode removalWeight momentumProduct particleEnergy
  simp only[norm_mul,mul_pow,norm_prod,←Finset.prod_pow,Real.exp_add,Real.exp_sum,
    ←Finset.prod_div_distrib,←Finset.prod_mul_distrib]
  -- factor the two finite species integrals, then each mode integral
  rw[integral_prod_mul,integral_fintype_prod_eq_prod,integral_fintype_prod_eq_prod]
  simp[weightedEvenAtom,weightedOddAtom,div_mul_eq_mul_div,mul_comm,mul_left_comm,mul_assoc]

/-- Sum of weights of the two parity rosters is the original raw
half-weight. No independent extra dimension is used for projection. -/
theorem roster_weight_partition(l:List Factor):
    ((∑ i:Fin(evenRoster l).length,((evenRoster l).get i).1.weight-1)+
       (∑ j:Fin(oddRoster l).length,((oddRoster l).get j).1.weight-1))+
      (evenRoster l).length+(oddRoster l).length=wordWeight l:=by
  induction l with
  | nil=>simp[evenRoster,oddRoster,wordWeight]
  | cons a l ih=>
    have ha:0<a.1.weight:=by cases a.1<;>simp[Letter.weight]
    cases h:isOdd a<;>
      simp[evenRoster,oddRoster,List.filter_cons,h,Fin.sum_univ_succ,
        wordWeight,List.get_cons_zero,List.get_cons_succ] at *<;>omega

def rosterConst(l:List Factor):ℝ:=
  (∏ i:Fin(evenRoster l).length,atomMomentConst((evenRoster l).get i))*
  (∏ j:Fin(oddRoster l).length,atomMomentConst((oddRoster l).get j))*
    ((evenRoster l).length.factorial:ℝ)*((oddRoster l).length.factorial:ℝ)

theorem rosterConst_nonneg(l:List Factor):0≤rosterConst l:=by
  unfold rosterConst
  exact mul_nonneg
    (mul_nonneg(mul_nonneg(Finset.prod_nonneg fun i _=>atomMomentConst_nonneg _)
      (Finset.prod_nonneg fun j _=>atomMomentConst_nonneg _))(by positivity))(by positivity)

theorem removal_weight_engineering(β:ℝ)(hβ:0<β)(l:List Factor)(x:E4)(star:Bool):
    removalMoment β(rosterMode l x star)*
      (((evenRoster l).length.factorial:ℝ)*((oddRoster l).length.factorial:ℝ))/
        β^((evenRoster l).length+(oddRoster l).length)≤
      rosterConst l/β^wordWeight l:=by
  rw[removalMoment_factor]
  have hE(i:Fin(evenRoster l).length):isOdd((evenRoster l).get i)=false:=by
    have h:=List.mem_filter.mp (List.get_mem(evenRoster l)i)
    simpa[evenRoster] using h.2
  have hO(j:Fin(oddRoster l).length):isOdd((oddRoster l).get j)=true:=by
    have h:=List.mem_filter.mp (List.get_mem(oddRoster l)j)
    simpa[oddRoster] using h.2
  calc
    _≤((∏ i:Fin(evenRoster l).length,atomMomentConst((evenRoster l).get i)/
        β^(((evenRoster l).get i).1.weight-1))*
        (∏ j:Fin(oddRoster l).length,atomMomentConst((oddRoster l).get j)/
        β^(((oddRoster l).get j).1.weight-1)))*
      (((evenRoster l).length.factorial:ℝ)*((oddRoster l).length.factorial:ℝ))/
        β^((evenRoster l).length+(oddRoster l).length):=by
      gcongr
      · exact Finset.prod_le_prod(fun _ _=>integral_nonneg(fun _=>by positivity))
          (fun i _=>weightedEvenAtom_bound β hβ _ x star(hE i))
      · exact Finset.prod_le_prod(fun _ _=>integral_nonneg(fun _=>by positivity))
          (fun j _=>weightedOddAtom_bound β hβ _ x star(hO j))
    _=_:=by
      unfold rosterConst
      rw[←roster_weight_partition l,pow_add,pow_add,pow_add,Finset.prod_div_distrib,
        Finset.prod_div_distrib,←Finset.prod_pow_eq_pow_sum,←Finset.prod_pow_eq_pow_sum]
      field_simp[hβ.ne'];ring

#print axioms LinearJets.RadialGaussian.removalMoment_factor
#print axioms LinearJets.RadialGaussian.removal_weight_engineering
end LinearJets.RadialGaussian
