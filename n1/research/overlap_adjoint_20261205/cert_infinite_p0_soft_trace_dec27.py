"""Exact interval linear transfer of six p0 q orientation scalars to fixed ideal graph.
Uses independently certified finite9 direct scalar and graph trace for normalization."""
import numpy as np,itertools,mpmath as mp
iv=mp.iv;iv.dps=50
def I(a):return iv.mpf([float(a[0]),float(a[1])])
def box(a):return (float(np.nextafter(float(a.a),-np.inf)),float(np.nextafter(float(a.b),np.inf)))
d=np.load('cert_q_scalar_clifford_p0000_bounds_dec27.npz');Q=d['Q'];lk={tuple(l):a for a,l in enumerate(d['aliases'])};g=np.load('cert_graph_nonlong_p0000_bounds_dec27.npz')['rows'];rows=[];total=iv.mpf(0)
for a,b in itertools.product(range(2),range(1,4)):
 l=[0]*4;l[1]=a
 for i in [0,2,3][:b]:l[i]=1
 k=tuple(l);f=next(r for r in g if tuple(r[:4])==k)
 qi=np.load('cert_q_infinite_p0_N48_'+str(a)+str(b)+'_bounds_dec27.npz')['rows'][0,-2:];qf=Q[lk[k],2,3];tf=f[-2:]
 ratio=I(tf)/I(qf);assert ratio.a>0 and I(qi).b<0
 tr=ratio*I(qi);w=int(f[4]);total+=w*tr
 print('rep',a,b,'weight',w,'graph linear factor',box(ratio),'infinite q',tuple(qi),'trace',box(tr),flush=True)
 rows.append([*l,w,*box(ratio),*qi,*box(tr)])
assert total.b<0 and sum(r[4]for r in rows)==78
print('CERT infinite-loop p0 full ideal trace',box(total),'oriented Wick integrand percolor',box(total/4),flush=True)
np.savez('cert_infinite_p0_soft_trace_bounds_dec27.npz',rows=rows,total=box(total),integrand=box(total/4))
