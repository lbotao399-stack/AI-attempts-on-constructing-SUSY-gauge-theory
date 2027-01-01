from pathlib import Path
mods=['ActualPortMarkedKernelShift432','ActualPortMarkedKernelDegrees432','ActualPortMarkedConjugateRank432','ActualPortMarkedLambdaEmbedding432','ActualPortMarkedShiftSourceMap432','ActualPortMarkedPhysicalChargeBlocks432','ActualPortMarkedFilledConjugate432','ActualPortMarkedCCRows432','ActualPortMarkedReaderTransform432','ActualPortMarkedFiniteCollapse432','ActualPortMarkedTermDegrees432']
imports=set()
bodies=[]
for m in mods:
    p=Path(m+'.lean');s=p.read_text();body=[]
    for line in s.splitlines():
        if line.startswith('import '):
            k=line.split()[1]
            if k not in mods:imports.add(k)
        else:body.append(line)
    bodies.append(f'\n/-! Exact body from {m}.lean; imports merged only. -/\n'+'\n'.join(body)+'\n')
Path('ActualPortMarkedAuxCore432.lean').write_text('\n'.join('import '+x for x in sorted(imports))+'\n'+'\n'.join(bodies))
