from pathlib import Path
from decimal import Decimal as D
import ast
import numpy as np
def d(x):return D(str(x))
def raw(x):return D(str(float(x)))
a,b=(np.load(f'e07_native_C_full_{i}.npz')for i in (0,13))
assert [(int(t['start']),int(t['end'])) for t in (a,b)]==[(0,13),(13,25)]
assert np.array_equal(a['anchor'],b['anchor']) and np.array_equal(a['anchor'],[3,14,9,2]) and np.array_equal(a['aw'],b['aw'])
for i in (0,13):
 f=Path(f'e07_native_C_wedge_full_{i}.txt').read_text()
 xs=ast.literal_eval(f.split('verified native C positive 25-node Radau ',1)[1].split(' moment precision ')[0])
 assert len(xs)==3 and max(4*(1-x*x) for x,w in xs)<1.04**2 and min(w for x,w in xs)>0
 assert sum(w for x,w in xs)<=1.000000000000001 and sum(w for x,w in xs)>=.999999999999999
 assert f.count('completed exact v node')==(13 if i==0 else 12)
assert max(raw(a['rm']),raw(b['rm']))<D('1e-29')
m,iso=map(d,[a['mass']+b['mass'],a['iso']+b['iso']])
assert D('.97')<m<D('.98')
center=[(d(x)+d(y))/m for x,y in zip(a['raw'],b['raw'])]
rad=[(d(x)+d(y))/(m-D('6e-7'))+c for x,y,c in zip(a['erracc'],b['erracc'],map(D,['1e-13','1e-18','1e-18']))]
w=d(a['aw'][0])
m_pad=D('6e-7')
print('native raw and divided moments',m,iso,m-iso,center)
print('ranges exact 0:13 and 13:25; count',25**4,'native mass interval',m-m_pad,m+m_pad)
for i,lab in enumerate(('scalar b','source d','paired gb+d')):
 l,h=center[i]-rad[i],center[i]+rad[i]
 print(lab,'directed interval',l,h,'raw active signed interval endpoints',sorted([w*l,w*h]))
print('total active signed paired center',w*center[2],'max residual and moments',np.maximum(a['maximum'],b['maximum']))
# Stronger original active connector enclosure available via actual physical Schur solve.
dx0,dx1,dy=map(D,['4.6e-8','1.6e-9','1.64e-12'])
assert dx1<dx0
# Correct the constant part of the pointwise radius only; other derivative terms left unchanged.
db=D(136)*(dx0**2-dx1**2)
dd=(dx0-dx1)*(D('6.9e-9')/2+D('8.5')*dy)
for k,name in enumerate(('scalar b','source d','paired gb+d')):
 rr=rad[k]-[db,dd,dd+D('4.70e-8')*db][k]
 assert rr>0
 low,high=center[k]-rr,center[k]+rr
 print('physical Schur refined',name,'radius',rr,'interval',low,high,'original w interval',sorted([w*low,w*high]))
m2=D('1e-8')
print('coupled minus isolated C bare-normalization interval',m-iso-2*m2,m-iso+2*m2)
