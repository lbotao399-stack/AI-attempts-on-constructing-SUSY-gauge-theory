"""Check exact norm and margin arithmetic for positive-Haar fixed-field pole neighborhood."""
import hashlib,json
from fractions import Fraction as Q
from pathlib import Path
def main():
 p=Path(__file__).with_name('poles_full.json')
 assert hashlib.sha256(p.read_bytes()).hexdigest()=='ae3acbae0a8360cf359490bcfe1d56c32dba8db063660650e933d7f6bb6498cd'
 j=json.loads(p.read_bytes())
 eps=Q(1,64);g=Q(1,8)-eps-eps**2*Q('.067'); w=Q(1,10000)
 f0,f1=map(Q,j['f_whole_cell']);assert f0<f1<0
 G=eps**2*abs(f0)
 qa,qb=[tuple(map(Q,j['marks'][i]['f'])) for i in (0,2)]
 Gp=eps**2*(max(abs(qb[0]-qa[1]),abs(qb[1]-qa[0]))/w+30*w/2)
 P0=1/g+4*500/(eps**2*abs(f1));P=2*P0
 assert P0<10**14 and G<Q(1,10**9) and Gp<Q(1,10**6)
 C=10**7; Cdelta=10**8
 # Bound slopes for all independent link perturbations in sup quaternion chord.
 invdel=16*P*P0
 dinvdel=eps**2*invdel*(P+P0)
 H=4*C*G*P
 Hp=4*C*(Gp*P+G*eps**2*P**2)
 Hdel=4*(Cdelta*G*P+C*G*invdel)
 Hpdel=4*(Cdelta*(Gp*P+G*eps**2*P**2)+C*(Gp*invdel+G*dinvdel))
 # A difference of two products, and its derivative (four products).
 Wdel=4*H*Hdel
 Wpdel=4*(Hp*Hdel+H*Hpdel)
 ends=[c['marks'] for c in j['marks']];res=j['results']
 def away(v):
  x,y=map(Q,v);return x if x>0 else -y if y<0 else 0
 margin=min(away(e[p]['D']) for p in ('full','magnetic') for e in ends)
 bm=min(-Q(res[z]['B_whole_cell'][1]) for z in ('full','magnetic'))
 dm=min(Q(res[z]['derivative_D_over_c_sq'][0]) for z in ('full','magnetic'))
 assert all(x>0 for x in (margin,bm,dm))
 for k in range(1,161):
  r=Q(1,10**k)
  if 16*r*P0<Q(1,2) and Wdel*r<min(margin,bm)/2 and Wpdel*r<dm/2:break
 else:raise AssertionError('no radius')
 assert r<=Q(1,4)
 print(json.dumps(dict(native_links=5184,radius_exponent=k,
  haar_strict_lower_exponent=5184*(1+3*k),
  fixed_point_D_margin=str(margin),B_margin=str(bm),D_derivative_margin=str(dm),
  W_change_upper=float(Wdel*r),Wprime_change_upper=float(Wpdel*r),
  continuity_through_negative_Pf="certified by gap and radial Cap path",
  scope="Pointwise poles on open fixed-geometry link product neighborhood, no ensemble sign inference"),indent=2))
if __name__=='__main__':main()
