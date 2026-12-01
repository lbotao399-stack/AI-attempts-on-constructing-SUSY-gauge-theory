"""Independent follow-up of root's stationary N=1 SYM calculation."""
import importlib.util
from pathlib import Path
path=Path(__file__).resolve().with_name('sym_quartic.py')
spec=importlib.util.spec_from_file_location('root_check',path)
m=importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
count=0
for fermions in [(j,) for j in range(4)]+[tuple(j for j in range(4) if j!=g) for g in range(4)]:
    alg,A,chi=m.fixtures(fermions,seed=3)
    a,psi=m.stationary(alg,A,chi)
    eg=m.field_scale(m.field_add(A,m.field_scale(a,-1)),2)
    ef=m.field_scale(m.field_add(chi,m.field_scale(psi,-1)),2)
    for spin in range(4):
        xi=[m.ZERO]*4; xi[spin]=m.ONE
        da,dpsi=m.supersymmetry(alg,a,psi,xi)
        pieces=[]
        for d,r in ((3,1),(2,2),(1,3)):
            residual=m.ward_pairing(alg,m.homogeneous(eg,d),m.homogeneous(ef,d),m.homogeneous(da,r),m.homogeneous(dpsi,r))
            pieces.append(residual.get(31,m.ZERO))
        assert sum(pieces,m.ZERO)==m.ZERO,(fermions,spin,pieces)
        count+=1
print(f'Independent review: {count} exact quartic Ward identities with different polarizations and all SUSY spin components passed.')
