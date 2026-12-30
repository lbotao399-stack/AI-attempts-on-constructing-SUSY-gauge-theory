"""Compare the ports with their exact source-body projection, without edits."""
from pathlib import Path
from difflib import unified_diff
D=Path(__file__).resolve().parent
def body(m):
    return '\n'.join(l for l in (D/'source'/f'{m}.lean').read_text().splitlines() if not l.startswith('import ')).lstrip()
def show(name,baseline):
    exact=(D/name).read_text()
    print(''.join(unified_diff(baseline.splitlines(True),exact.splitlines(True),fromfile='source-body/'+name,tofile='port/'+name)),end='')
s=body('Sandwich').split('def reading')[0]+'\nend TwistedVacuum\nend\n'
q=body('Ket').split('def quantize')[1].split('def createPair')[0]
parts=[s,body('Algebra'),'''
noncomputable section
namespace TwistedVacuum
variable {Q A : Type} [NormedRing A] [NormedAlgebra ℂ A]
open scoped BigOperators
def quantize'''+q+'''end TwistedVacuum
end
''']
for m in ['Bits','StringSign','Creation','Occupation','Klein','TwoSides','Products','Ordering','Emission']:
    parts.append(body(m))
h=(D/'NativeCAR432.lean').read_text().split('/-! Matrix kernels on the two halves')[0]
show('NativeCAR432.lean',h+'\n\n'.join(parts)+'\n')
parts=[body(m) for m in ['Power','Speed','Powers','Generator','Euler','Semigroup','Positive','Series','Cone']]
s=body('Sandwich')
parts.append(s.split('abbrev Mat')[0]+'def reading'+s.split('def reading')[1])
parts[-1]='\n'.join(l for l in parts[-1].splitlines() if l not in [f'#print axioms TwistedVacuum.{m}' for m in ['Mat','Map','both','both_apply','combine']])
parts += [body(m) for m in ['CompletelyPositive','Dynamics','Flow','Scalar','Sign']]
h=(D/'NativeFlow432.lean').read_text().split('/-! A telescoping estimate')[0]
show('NativeFlow432.lean',h+'\n\n'.join(parts)+'\n')
show('NativeAdjoint432.lean','import NativeFlow432\n'+(D/'source/Adjoint.lean').read_text().split('\n',1)[1])
parts=['\n'.join(l for l in (D/'source'/f'{m}.lean').read_text().splitlines() if not l.startswith('import ')) for m in ['Separate','Relations','Pure','BothSides','Endcaps']]
show('NativeEndcaps432.lean','import NativeFlow432\n\n'+'\n\n'.join(parts))
