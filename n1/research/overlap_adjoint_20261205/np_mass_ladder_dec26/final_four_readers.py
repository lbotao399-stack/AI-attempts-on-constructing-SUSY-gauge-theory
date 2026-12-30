import numpy as np,json,readers as R,bridge as B,ladder as L
with np.load('joint_four_944831.npz',allow_pickle=False) as z:
 g=B.Geometry(tuple(z['shape']));ids=z['event_config_ids'][-1];UU=z['U'][ids];AA=z['Aev'][ids];tags=z['config_tags'][ids];ms=z['masses']
for cid,m,tag,U,A in zip(ids,ms,tags,UU,AA):
 if A.min()<1e-6:
  print(json.dumps(dict(cid=int(cid),mass=m,tag=int(tag),skip='near kernel requires exterior')),flush=True);continue
 k,info,res,nv,nt,calls=R.k_s(g,U)
 print(json.dumps(dict(cid=int(cid),mass=m,tag=int(tag),ks_real=k.real.tolist(),ks_imag=k.imag.tolist(),cg=info,d_residual=res,v_norm=nv,reader_norm=nt,sign_calls=calls,min_A=float(A.min()),logweight0=L.logpf(A,0)-L.logpf(A,m))),flush=True)
