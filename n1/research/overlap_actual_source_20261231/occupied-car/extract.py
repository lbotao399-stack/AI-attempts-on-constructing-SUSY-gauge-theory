from pathlib import Path
import subprocess,json,re
here=Path(__file__).resolve().parent;repo=here/'../../candidate'
main='79291abedfb9487f0611b92140a3ba7b2ec7365b'
tree=subprocess.check_output(['git','-C',str(repo),'ls-tree','-r','--name-only',main],text=True).splitlines()
mods='''ActualU2ExteriorCAR ActualU2BerezinAnnihilation ActualU2PairParticleHole ActualU2LinearParticleHole ActualU2FieldExteriorRepresentation ActualU2WickNormalOrdering ActualU2ReferenceBra ActualU2ActualParticleHoleWick ActualU2FieldColumn ActualU2PhysicalTopFunctional ActualU2OccupiedWardOperators ActualU2OccupiedFunctionalWard ActualU2PairedTopRecursion ActualU2OccupiedWedgeAnnihilation ActualU2ExteriorDerivation ActualU2PairVacuumProduct ActualU2TopPairFactorRead ActualU2TopReferenceVacuum ActualU2TopVacuumWord ActualU2GaussianDifferential ActualU2GaussianExpWard ActualU2GaussianWardUniqueness ActualU2PairWardTransfer'''.split()
hist=mods+['ActualU2ExteriorBerezin','ActualU2ExteriorGaussianExpansion','ActualU2GaussianProductRead','ActualU2GaussianIntegralRead']
receipts=[]
for m in hist:
 p=next(p for p in tree if p.endswith('/'+m+'.lean') and '20261228' in p)
 b=subprocess.check_output(['git','-C',str(repo),'rev-parse',f'{main}:{p}'],text=True).strip()
 s=subprocess.check_output(['git','-C',str(repo),'show',f'{main}:{p}'],text=True)
 (here/'historical'/f'{m}.lean.txt').write_text(s)
 receipts.append({'module':m,'path':p,'blob':b,'lines':len(s.splitlines())})
 if m not in mods: continue
 # Preserve actual proof body; only known declarations are aliases to already checked identical definitions.
 if m=='ActualU2GaussianDifferential':
  s=s.replace('def gaussianQ (A:Matrix (Fin N) (Fin N) ℂ):Ext N := (1/2:ℂ) • quadraticSum A','export Step17Source.Occupied.Flat (gaussianQ)')
 if m=='ActualU2GaussianExpWard':
  s=re.sub(r'def gaussianExp \(A:Matrix \(Fin N\) \(Fin N\) ℂ\) \(m:ℕ\):Ext N :=\n    ∑ r ∈ Finset.range \(m\+1\), \(r.factorial:ℂ\)⁻¹ • gaussianQ A\^r','export Step17Source.Occupied.Flat (gaussianExp)',s)
 (here/'src'/'XuGap'/f'{m}.lean').write_text(s)
(here/'HISTORICAL_PINS.json').write_text(json.dumps(receipts,indent=2)+'\n')
def alias(m,im,items,extra=''):
 (here/'src'/'XuGap'/f'{m}.lean').write_text(
  f'import {im}\nnamespace XuGap.{m}\nnoncomputable section\nexport Step17Source.Occupied.Flat ({items})\n{extra}\nend\nend XuGap.{m}\n')
alias('ActualU2ExteriorBerezin','ActualLinkedWardMatrix','Ext berezinGrades berezin berezin_top berezin_other_degree exterior_concat berezin_basis_perm berezin_basis_noninjective exteriorExpandedGaussian berezin_expansion_agrees')
alias('ActualU2ExteriorGaussianExpansion','XuGap.ActualU2BerezinAnnihilation','basisV letter basisV_expand exterior_wedge_expand quadraticSum choicePair pair_flatten quadratic_power_expand')
alias('ActualU2GaussianProductRead','XuGap.ActualU2ExteriorGaussianExpansion','choiceEquiv expanded_gaussian_is_product ordered_word_gaussian_product')
alias('ActualU2GaussianIntegralRead','XuGap.ActualU2GaussianExpWard','gaussianIntegralAt gaussian_read_other_degree gaussian_read_valid gaussian_read_invalid gaussian_read_full',
'''
open scoped Matrix BigOperators
open ActualU2ExteriorBerezin ActualU2ExteriorGaussianExpansion ActualU2GaussianExpWard
open XuGap.ActualFiniteSU2OverlapU01
theorem gaussian_integral_top {m:ℕ} (A:Matrix (Fin (2*m)) (Fin (2*m)) ℂ):
    gaussianIntegral A (ExteriorAlgebra.ιMulti ℂ (2*m) (Pi.basisFun ℂ (Fin (2*m))))=1 := by
  have h:=gaussian_read_valid (2*m) 0 m (by omega) A (Pi.basisFun ℂ (Fin (2*m)))
  change gaussianIntegralAt A m (ExteriorAlgebra.ιMulti ℂ (2*m) (Pi.basisFun ℂ (Fin (2*m))))=
    orderedWord (2*m) (2*m) A (Pi.basisFun ℂ (Fin (2*m))) at h
  rw [ordered_word_gaussian_product (2*m) 0] at h
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one,inv_one,one_smul,berezin_top] at h
  have e : (fun i=>Pi.basisFun ℂ (Fin (2*m)) i)=(1:Matrix (Fin (2*m)) (Fin (2*m)) ℂ) := by
    ext i j
    simp [Pi.basisFun_apply,Matrix.one_apply,Pi.single_apply,eq_comm]
  have d : Matrix.det ((Pi.basisFun ℂ (Fin (2*m))):Fin (2*m)→Fin (2*m)→ℂ)=1 := by
    change Matrix.det (fun j=>Pi.basisFun ℂ (Fin (2*m)) j)=1
    rw [e,Matrix.det_one]
  simpa only [d] using h
#print axioms gaussian_integral_top
'''.replace('rw [ordered_word_gaussian_product','rw [Step17Source.Occupied.Flat.ordered_word_gaussian_product'))
