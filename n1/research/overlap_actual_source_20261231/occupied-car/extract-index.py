from pathlib import Path
import subprocess,json,re
here=Path(__file__).resolve().parent;repo=here/'../../candidate'
main='79291abedfb9487f0611b92140a3ba7b2ec7365b'
tree=subprocess.check_output(['git','-C',str(repo),'ls-tree','-r','--name-only',main],text=True).splitlines()
def get(m):
 p=next(p for p in tree if p.endswith('/'+m+'.lean') and '20261228' in p)
 b=subprocess.check_output(['git','-C',str(repo),'rev-parse',f'{main}:{p}'],text=True).strip()
 s=subprocess.check_output(['git','-C',str(repo),'show',f'{main}:{p}'],text=True)
 (here/'historical'/f'{m}.lean.txt').write_text(s)
 return s,{'module':m,'path':p,'blob':b}
names=['ActualU2PairPfStandard','ActualU2ChargeOrientation','ActualU2NativeParticleHole','ActualU2NativeOccupiedTransport','ActualU2NativeTopOrientation','ActualU2NativeOccupiedWedge','ActualU2NativeOccupiedWard','ActualU2NativeRawOccupiedIdentity']
sources={}; pins=[]
for m in names:
 s,p=get(m);sources[m]=s;pins.append(p)
(here/'INDEX_PINS.json').write_text(json.dumps(pins,indent=2)+'\n')
def cut(m,start,stop):
 s=sources[m];return s[s.index(start):s.index(stop)]
s='''import XuGap.ActualU2OccupiedWardOperators
import ActualLinkedWardMatrix
import Mathlib.Data.List.NodupEquivFin
import Mathlib.LinearAlgebra.Matrix.Permutation
set_option linter.unnecessarySeqFocus false
namespace Step17Source.Occupied.NativePair
noncomputable section
open scoped Matrix BigOperators
open Equiv Equiv.Perm XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU2PairParticleHole XuGap.ActualU2FieldExteriorRepresentation
open XuGap.ActualU2PhysicalTopFunctional XuGap.ActualU2OccupiedWardOperators
open Step17Source.Occupied.Native Step17Source.Occupied.Reindex
abbrev PairIndex (p:ℕ):=Fin p × Fin 2
'''
s+=cut('ActualU2PairPfStandard','def pairMatrix','theorem ')
# strip trailing any prior section/import? print for verify
s+=cut('ActualU2ChargeOrientation','def pairSlot','theorem chargeSpin_literal')
s+=cut('ActualU2ChargeOrientation','abbrev Vcount','theorem pairWeight_positive')
s+=cut('ActualU2NativeParticleHole','def nativePlus','theorem native_contact_basis')
s+=cut('ActualU2NativeParticleHole','theorem local_pair_chir','#print axioms')
s+='''
variable {n:ℕ}
'''
s+=cut('ActualU2NativeOccupiedTransport','def pairNative','theorem native_pairJ_entry')
s=s.replace('  rw [Matrix.submatrix_mul A B (pairToSlot n) (pairToSlot n) (pairToSlot n) (pairToSlot n).bijective]','  rw [Matrix.submatrix_mul_equiv A B (pairToSlot n) (pairToSlot n) (pairToSlot n)]')
s+='''
variable (N : ℕ+)
'''
x=cut('ActualU2NativeOccupiedTransport','theorem native_pairJ_entry','#print axioms')
# first two theorems specialized to actual source J, then chir_offdiag generic
a=x.index('theorem chir_offdiag')
y=x[:a].replace('(pairCount n)','(pairCount N.val)').replace('(J:Op n)','(J N)').replace('pairToSlot n','pairToSlot N.val').replace('Vcount n','Vcount N.val').replace('siteOrder n','siteOrder N.val')
# historical "rw [pairNative_apply]" and "simp native_pairJ_entry" needs explicit N inferred from J p.
y=y.replace('simp only [native_pairJ_entry]','simp only [native_pairJ_entry N]')
z=x[a:].replace('Slot n','Slot N.val').replace('(chir:Op n)','(chir:Op N.val)').replace('(chirPlus:Op n)','(chirPlus N)').replace('(chirMinus:Op n)','(chirMinus N)').replace('(nativePlus n)','(nativePlus N.val)').replace('nativePlus n ','nativePlus N.val ').replace('pairToSlot n','pairToSlot N.val')
z=z.replace('chir_offdiag _ _ hh','chir_offdiag N _ _ hh').replace('rw [chirMinus_eq_compl,pairNative_sub,pairNative_one,pairNative_plus]','rw [chirMinus_eq_compl,pairNative_sub,pairNative_one,pairNative_plus]')
s+=y+z
s+='''end
end Step17Source.Occupied.NativePair
#print axioms Step17Source.Occupied.NativePair.chargePairPerm_even
#print axioms Step17Source.Occupied.NativePair.pairNative_J
#print axioms Step17Source.Occupied.NativePair.pairNative_plus
#print axioms Step17Source.Occupied.NativePair.pairNative_minus
'''
(here/'src'/'NativePairIndex.lean').write_text(s)
