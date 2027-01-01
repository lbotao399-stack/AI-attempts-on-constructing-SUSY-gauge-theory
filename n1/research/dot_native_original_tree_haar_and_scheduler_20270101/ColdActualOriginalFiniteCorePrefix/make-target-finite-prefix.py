from pathlib import Path
import hashlib,json
files={
 'Step01':[(10,16)],
 'Step02':[(12,55),(61,65),(67,67),(81,98)],
 'Symmetry':[(9,10)],
 'Functional':[(9,13)],
 'Haar':[(7,43)],
 'Target':[(17,78)],
}
pins={}
def frag(m,a,b):
 p=Path(f'project/Paper/{m}.lean')
 v=p.read_text().splitlines(True)
 pins[str(p)]=hashlib.sha256(p.read_bytes()).hexdigest()
 return ''.join(v[a-1:b])
head='''import ActualPortTargetCFCMarkedCorrelation432
import ActualPortMarkedBilinearLiteral432
import Mathlib.Data.Real.Sign

/-! Exact literal definitions from the original pinned Paper.Step01,
Step02, Symmetry, Functional, Haar and Target sources. This separate
native declaration-prefix module intentionally does NOT coimport the
full original Paper modules, which have a heavy unrelated proof closure.
All physical finite definitions keep their original names and bodies. -/
namespace Paper
open Matrix Complex MeasureTheory Filter
open scoped Topology ContDiff SchwartzMap InnerProductSpace Matrix.Norms.L2Operator Kronecker ComplexOrder
noncomputable section
set_option maxHeartbeats 1800000
'''
a=frag('Step01',10,16)+frag('Step02',12,55)+frag('Symmetry',9,10)+frag('Functional',9,13)+frag('Haar',7,43)+frag('Target',17,78)
body='''
end
noncomputable section
open YM.CF YM.CF.Lat
attribute [local instance] opCStarAlgebra
theorem adjoint_unitary (g:SU2):adjoint g∈unitaryGroup (Fin 3) ℂ:=by
  have h:=actualPortTargetMatrixAdjointLiteral432 g
  change (actualPortTargetMatrixAdjointHom432 g).val=adjoint g at h
  rw [←h]
  exact (actualPortTargetMatrixAdjointHom432 g).property
theorem adjoint_one:adjoint 1=1:=by
  have h:=actualPortTargetMatrixAdjointLiteral432 (1:SU2)
  change (actualPortTargetMatrixAdjointHom432 1).val=adjoint 1 at h
  rw [←h,map_one]
  rfl
theorem adjoint_mul (g h:SU2):adjoint (g*h)=adjoint g*adjoint h:=by
  have h1:=actualPortTargetMatrixAdjointLiteral432 g
  have h2:=actualPortTargetMatrixAdjointLiteral432 h
  have h3:=actualPortTargetMatrixAdjointLiteral432 (g*h)
  change (actualPortTargetMatrixAdjointHom432 g).val=adjoint g at h1
  change (actualPortTargetMatrixAdjointHom432 h).val=adjoint h at h2
  change (actualPortTargetMatrixAdjointHom432 (g*h)).val=adjoint (g*h) at h3
  rw [←h3,←h1,←h2,map_mul]
  rfl
'''
body+=frag('Step02',61,65)+'\nsection\n'+frag('Step02',67,67)+frag('Step02',81,98)+'''
end
end
end Paper

namespace Paper
open YM YM.CF YM.CF.Lat Matrix MeasureTheory
noncomputable section
theorem actualPaperPauliDefEq432 : actualPortTargetPauli432=pauli := rfl
theorem actualPaperAdjointDefEq432 (g:SU2):actualPortTargetAdjoint432 g=adjoint g:=rfl
theorem actualPaperHaarDefEq432 : actualPortTargetHaarLight432=haar:=rfl
theorem actualPaperGaugeMeasureDefEq432 (N:ℕ+):actualPortTargetGaugeMeasureLight432 N=gaugeMeasure N:=rfl
theorem actualPaperFineLinksDefEq432 {N:ℕ+}(U:GaugeField (N*2)):actualPortTargetFineLink432 U=fermionLinks U:=rfl
theorem actualPaperWilsonWeightDefEq432 {N:ℕ+}(β:ℝ)(c:SU2→ℝ)(U:GaugeField N):actualPortTargetWilsonWeight432 β c U=wilsonWeight β c U:=rfl
end
end Paper
#print axioms Paper.adjoint_unitary
#print axioms Paper.adjoint_one
#print axioms Paper.adjoint_mul
#print axioms Paper.hermitian_is
#print axioms Paper.actualPaperGaugeMeasureDefEq432
'''
# Reuse exact inspected native root binder bodies, excluding only full
# original imports. Every theorem target is same literal prefix type.
for file in ['ActualPaperTargetMatrixCFCAliases432.lean','ActualPaperTargetMarkedRebind432.lean','ActualPaperTargetCFCMarkedOriginal432.lean','ActualPaperTargetCFCCorrelationOriginal432.lean']:
 p=Path(file)
 pins[str(p)]=hashlib.sha256(p.read_bytes()).hexdigest()
 lines=p.read_text().splitlines(True)
 body+='\n'+''.join(l for l in lines if not l.startswith('import '))
Path('ActualPaperTargetFiniteOriginalPrefix432.lean').write_text(head+a+body)
Path('target-finite-prefix-source-pins.json').write_text(json.dumps(pins,sort_keys=True,indent=2)+'\n')
