from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
with redirect_stdout(StringIO()):
 exec(compile(Path(__file__).with_name('seven_gate.py').read_text(),'<sealed seven gate>','exec'))
assert R<F('1.18')
muR=R*F('1.07')
dw=f-F('.01382')
kdiff=cross**2*wd
n=F('.01382')
cbound=sh(muR)*((2*n*dw+dw**2)*sh(envelope(2,k,mg))+n**2*kdiff*sh(envelope(4,k,mg)))
root=sl(F('6.26967e-8')/R)-sh(F(5,4))*cbound
assert root>0
lower=root**2-cbound**2/4
assert lower>F('4.0786e-8')
assert cbound/4<F('6.5e-6')
print('actual matched mixed-difference epsilon',float(cbound))
print('actual full nonreflection eight-open pressure lower',float(lower))
print('actual full nonreflection eight-open U RMS upper',float(cbound/4))
