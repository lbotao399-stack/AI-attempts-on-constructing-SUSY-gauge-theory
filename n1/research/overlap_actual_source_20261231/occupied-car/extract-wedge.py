from pathlib import Path
import re
here=Path(__file__).resolve().parent
def src(m):
 return (here/'historical'/f'{m}.lean.txt').read_text()
# Top orientation exact definition/proof slice, same even-side hypothesis.
s=src('ActualU2NativeTopOrientation')
s='''import NativePairIndex
import XuGap.ActualU2TopReferenceVacuum
import XuGap.ActualU2TopVacuumWord
import Mathlib.Data.List.NodupEquivFin
namespace Step17Source.Occupied.NativePair
noncomputable section
open scoped BigOperators Matrix
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU2ReferenceBra XuGap.ActualU2TopReferenceVacuum XuGap.ActualU2TopVacuumWord
open XuGap.ActualU2PhysicalTopFunctional XuGap.ActualU2PairParticleHole
'''+s[s.index('def nativePairList'):s.index('#print axioms')]+'''
end
end Step17Source.Occupied.NativePair
#print axioms Step17Source.Occupied.NativePair.nativePlusList_length
#print axioms Step17Source.Occupied.NativePair.native_reference_top_vacuum
'''
(here/'src'/'NativeTopOrientation.lean').write_text(s)
s=src('ActualU2NativeOccupiedWedge')
s=s[s.index('def pairedVec'):s.index('#print axioms')]
# Actual same linked original geometry. Replace only the analytic proof inputs
# with verified actual projection/antiunitary theorems; retain CAR/wedge bodies.
s=s.replace('(n:ℕ)','(N:ℕ+)').replace('pairCount n','pairCount N.val').replace('Euc n','Euc N').replace('Slot n','Slot N.val').replace('Op n','Op N.val')
for ident in ['pairToSlot','pairedVec','pairedVecInv']:
 s=s.replace(f'{ident} n',f'{ident} N.val' if ident=='pairToSlot' else f'{ident} N')
s=s.replace('cvec x','cvec N x').replace('cvec y','cvec N y').replace('cvec (','cvec N (')
s=s.replace('nativeAntiunitary','antiunitary N').replace('(J:Op N.val)','(J N)').replace('pairNative_J]','pairNative_J N]')
s=s.replace('pairedVec_J]','pairedVec_J N]').replace('pairJ_dual_partner u.1','pairJ_dual_partner N u.1').replace('pairJ_dual_partner v.1','pairJ_dual_partner N v.1')
s=s.replace('pairedColumns L','pairedColumns N L').replace('pairedColumns]','pairedColumns]').replace('nativePlus n','nativePlus N.val')
s=s.replace('occupiedRange U','occupiedRange N U').replace('occupied U','occupiedLinked N U').replace('Config n','Paper.GaugeField (N*2)')
s=s.replace('GoodPairs antiunitary N', 'GoodPairs (antiunitary N)')
s=s.replace('antiunitary N,','antiunitary,').replace('pairedVec_inverse x','pairedVec_inverse N x').replace('←pairedVec_operator]','←pairedVec_operator N]').replace('pairedVec_operator,','pairedVec_operator N,')
s=s.replace('native_antiunitary','antiunitary_')
s=s.replace('theorem occupied_vec_fixed (β:ℝ) (U:Paper.GaugeField (N*2)) (h:gaugeDensity β U≠0)','theorem occupied_vec_fixed (U:Paper.GaugeField (N*2)) (h:Paper.Regular (Paper.fermionLinks U))')
s=s.replace('rw [Matrix.mulVec_mulVec,occupied_projector β U h]', 'rw [Matrix.mulVec_mulVec]\n  exact congrArg (fun A : Op N.val => (A *ᵥ fun i=>x i) j) (occupied_projection N U h).1')
s=s.replace('theorem pair_native_dual_zero (β:ℝ) (U:Paper.GaugeField (N*2)) (h:gaugeDensity β U≠0)','theorem pair_native_dual_zero (U:Paper.GaugeField (N*2)) (h:Paper.Regular (Paper.fermionLinks U))')
s=s.replace('theorem pair_native_annihilation (β:ℝ) (U:Paper.GaugeField (N*2)) (h:gaugeDensity β U≠0)','theorem pair_native_annihilation (U:Paper.GaugeField (N*2)) (h:Paper.Regular (Paper.fermionLinks U))')
s=s.replace('occupied_vec_fixed β U h','occupied_vec_fixed N U h').replace('occupied_selfadjoint β U h','(occupied_projection N U h).2')
s=s.replace('pair_native_dual_zero β U h','pair_native_dual_zero N U h')
s=s.replace('pairedVec_dual_inner]','pairedVec_dual_inner N]').replace('pairedVec_J]','pairedVec_J N]')
s=s.replace('conjugate_matrix_vector (1-','conjugate_matrix_vector N (1-')
s=s.replace('dual_pairwise L','dual_pairwise N L')
# Mark actual row/col vector names explicit in old code; corrections will be independently reviewed.
s='''import NativePairIndex
import XuGap.ActualU2OccupiedWedgeAnnihilation
import XuGap.ActualU2PairedTopRecursion
set_option linter.unusedSectionVars false
namespace Step17Source.Occupied.NativePair
noncomputable section
open scoped Matrix BigOperators InnerProductSpace
open Matrix XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU2PairParticleHole XuGap.ActualU2PhysicalTopFunctional
open XuGap.ActualU2QuaternionicBasis XuGap.ActualU2ExteriorCAR
open XuGap.ActualU2OccupiedWedgeAnnihilation XuGap.ActualU2PairedTopRecursion
open Step17Source.Occupied.Native Step17Source.Occupied.Reindex
variable (N : ℕ+)
'''+s+'''
end
end Step17Source.Occupied.NativePair
#print axioms Step17Source.Occupied.NativePair.native_pair_top_recursion
#print axioms Step17Source.Occupied.NativePair.pair_native_creation
#print axioms Step17Source.Occupied.NativePair.pair_native_annihilation
'''
(here/'src'/'NativeLinkedWedge.lean').write_text(s)
