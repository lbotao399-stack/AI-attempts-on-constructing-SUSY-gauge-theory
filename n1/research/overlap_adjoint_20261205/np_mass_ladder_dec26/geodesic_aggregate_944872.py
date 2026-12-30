"""Independent aggregate of saved actual and analytic flat protected profiles."""
import json,numpy as np
def read(p):return [json.loads(s) for s in open(p)]
def C(x):return np.asarray(x['real'])+1j*np.asarray(x['imag'])
def agg(s,rows):
 p=[r['protected'] for r in rows];a={k:sum(complex(C(q[k])) for q in p) for k in ('canonical_AA_full','M_sym','Fcross','Ffull','axial_local_product','quadratic_pseudovector','det_discrepancy')}
 w=np.array([C(q['w']) for q in p]);m=max(float(np.max(abs(C(q['w'])))) for q in p)
 v=np.array([C(q['v']) for q in p]);err={k:max(q['errors'][k] for q in p) for k in p[0]['errors']}
 val=dict(s=s,**{k:{"real":z.real,"imag":z.imag} for k,z in a.items()},wmax=m,protected_ratio=(1-a['Ffull']/(4*a['M_sym'])).real,errors=err)
 if s>0:val.update(Fcross_over_s2=a['Fcross'].real/s**2,Ffull_over_s2=a['Ffull'].real/s**2,local_over_s2=a['axial_local_product'].real/s**2,Fquad_over_s2=a['quadratic_pseudovector'].real/s**2)
 return val,w
rows=[(0, read('flat_protected_944872.jsonl')[0]['profiles'])]+[(d['s'],d['data']['profiles']) for d in read('geodesic_944872.jsonl') if d['event']=='point']+[(1,read('larger_944872.jsonl')[-1]['profiles'])]
a=[agg(s,r) for s,r in rows]
w1=a[-1][1];b1=w1.ravel()
for d,w in a:
 s=d['s']
 if s>0:d['w_over_s_vs_final_rel']=float(np.linalg.norm(w/s-w1)/np.linalg.norm(w1))
 print(json.dumps(d))
if len(a)>3:
 s=np.array([d['s'] for d,_ in a if d['s']>0])
 y=np.array([d['Fquad_over_s2'] for d,_ in a if d['s']>0])
 for deg in [1,2]:
  q=np.polynomial.polynomial.polyfit(s,y,deg);print(json.dumps(dict(fit_degree=deg,coef=q.tolist(),relative_residual=float(np.linalg.norm(np.polynomial.polynomial.polyval(s,q)-y)/np.linalg.norm(y)))))
