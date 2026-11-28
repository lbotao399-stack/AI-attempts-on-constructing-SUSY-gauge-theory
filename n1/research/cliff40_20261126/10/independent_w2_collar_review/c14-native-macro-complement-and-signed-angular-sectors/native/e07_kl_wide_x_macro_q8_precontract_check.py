from e07_kl_wide_x_macro_q8_precontract import *
from time import monotonic
vals=lambda n:json.loads(Path(n).read_text())
r0=vals('e07_kl_wide_x_complete_r_radial_rule.json')
xx=vals('e07_kl_wide_x_true_gauss3.json')
pp=vals('e07_kl_wide_x_p_gaussian_one_node.json')
d=vals('e07_kl_wide_x_macro_quiet_FULL_joint.json')
R=1-iv.mpf('2e-6')*read(r0['nodes'][1]);X=read(xx['nodes'][1])
phi=(1+iv.sqrt(5))/2;t=iv.sqrt(1+phi*phi)
L=[(0,a,b*phi)for a in (-1,1)for b in (-1,1)]+[(b*phi,0,a)for a in (-1,1)for b in (-1,1)]+[(a,b*phi,0)for a in (-1,1)for b in (-1,1)]
def ang(c,l):return (c,*(v*iv.sqrt(1-c*c)/t for v in L[l]))
V={p:(read(pp['p_cos']),read(pp['p_sin']),0,0),r:(R,iv.sqrt(1-R*R),0,0),x:ang(X,0),q:cay('.00000025',3)}
t0=monotonic();z=precontract(V);t1=monotonic()
rows=[]
for i,j in [(0,0),(1,2),(2,11)]:
 v=z(ang(read(xx['nodes'][i]),j))
 w=list(map(read,d['tape'][12*i+j]['pairs'][0]))
 assert all(x.a<=y.b and y.a<=x.b for x,y in zip(v,w))
 rows.append([i,j,[x._mpi_ for x in v]])
t2=monotonic()
print('directed independent 40x40 overlap, exact precontract three native rows:',t1-t0,t2-t1)
Path('e07_kl_wide_x_macro_q8_precontract_check.json').write_text(json.dumps(dict(rows=rows,cache_seconds=t1-t0,atom_seconds=t2-t1,lib=sha256(Path('e07_kl_wide_x_macro_q8_precontract.py').read_bytes()).hexdigest()))+'\n')
