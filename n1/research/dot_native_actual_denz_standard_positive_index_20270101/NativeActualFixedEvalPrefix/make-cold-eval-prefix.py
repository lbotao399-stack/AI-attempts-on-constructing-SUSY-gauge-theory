from pathlib import Path
import hashlib
sources = {'project/YM/CF/Fixed/Fine.lean':'238105c0fa98cd9de731240d3c623ee51411362c2cf1c8c9551bf14daed3e02f','project/YM/CF/Fixed/MirrorFunctional.lean':'78e7486185f975617373090e1602e3a8795f74e901b84f5004b69664cd7c9c96'}
for p,h in sources.items():
    assert hashlib.sha256(Path(p).read_bytes()).hexdigest()==h
f=Path('project/YM/CF/Fixed/Fine.lean').read_text().splitlines(True)
m=Path('project/YM/CF/Fixed/MirrorFunctional.lean').read_text().splitlines(True)
assert f[70].startswith('abbrev Test') and m[61].startswith('def functional') and m[107].startswith('def numerator') and m[112].startswith('def evalNormalized')
head='''import YM.CF.Scree.Locus
/-! Original exact SHA-pinned declaration prefix for the evaluated test.
Only original Test, functional, numerator, evalNormalized declarations,
not full MirrorFunctional module. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Fixed
open Function NormedSpace Filter Metric Finset Lattice Wilson Cube MeasureTheory Spire
open SU Lat Fock Scroll Tulip Skye Scree RG Dial
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace BigOperators Kronecker Topology
attribute [local instance] opCStarAlgebra
'''
body=''.join(f[70:71])+'\nvariable {N:Side}\n'+''.join(m[61:63])+'\n'+''.join(m[100:113])
Path('ActualPortFixedEvalOriginalPrefix432.lean').write_text(head+body+'\nend\nend YM.CF.Fixed\n#print axioms YM.CF.Fixed.functional\n#print axioms YM.CF.Fixed.numerator\n#print axioms YM.CF.Fixed.evalNormalized\n')
