from pathlib import Path
from mpmath import iv
from hashlib import sha256
import json,sys
iv.dps=37
paths={}
def load(p):
 p=Path(p);paths[p.name]=sha256(p.read_bytes()).hexdigest()
 return json.loads(p.read_text())
def z(v):return iv.make_mpf(tuple(tuple(t)for t in v))
R=load('e07_kl_wide_x_complete_r_radial_rule.json')
W=[z(v)for v in R['weights']]
A=z(load('e07_kl_wide_x_complete_pr_radial_gate.json')['complete_radial_frozen'])
C=z(load('e07_kl_wide_x_transverse_r_radial_gate.json')['color3'])
Q=load('e07_kl_wide_x_r_sphere_7line_check.json')
assert Q['degree']==4 and len(Q['lines'])==7
p=z(load('e07_kl_wide_x_p_gaussian_one_node.json')['multiplier'])
def mean(key):
 a=[]
 for j in range(3):
  y=load(f'e07_kl_wide_x_directed_cofactor_fullr_{key}_{j}.json')
  assert len(y['nodes'])==72
  v=z(y['even']); assert v.delta.b<iv.mpf('1e-36')
  a.append(v)
 return sum(w*v for w,v in zip(W,a))
B=p*mean('color2')
axis=(A+B+C)/3
print('three actual axis-line radial means',A,B,C,'axis avg',axis)
if '--axes' in sys.argv:sys.exit()
# Only the combined cube orbit has the needed p parity; split individual
# returned quantities are at p* and are not asserted to be full p integrals.
cube_lines=[mean(f'cube{i}')for i in range(4)]
cube=p*sum(cube_lines)/4
total=(2*axis+3*cube)/5
print('full p/r native true angular sphere frozen',total,'cube orbit',cube)
assert total.a>0 or total.b<0
out=dict(scope='m0 frozen actual nonp/nonr/nonx exterior; full p radial and r radial and whole relative r sphere, full x; no physical collar yet',axis_lines=[v._mpi_ for v in (A,B,C)],cube_at_single_pstar=[v._mpi_ for v in cube_lines],cube_fully_p_integrated=cube._mpi_,complete_sphere_raw=total._mpi_,inputs=paths)
Path('e07_kl_wide_x_r_sphere_true_full_gate.json').write_text(json.dumps(out,indent=2)+'\n')
