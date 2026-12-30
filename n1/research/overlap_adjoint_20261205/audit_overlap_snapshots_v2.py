#!/usr/bin/env python3
"""Reconstruct every retained finite gauge/auxiliary sample without pickle."""
import os,sys,importlib.util
for k in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS'):os.environ[k]='1'
import numpy as np
from pathlib import Path
root=Path(__file__).resolve().parent
for stem in ('2222','2226'):
    with np.load(root/f'pilot_overlap_{stem}_v2.npz',allow_pickle=False) as d:
        sys.argv=['verify','--shape',','.join(map(str,d['chain0_shape_array']))]
        s=importlib.util.spec_from_file_location('pilot'+stem,root/'pilot_overlap_gauge_neutral_v2.py');m=importlib.util.module_from_spec(s);s.loader.exec_module(m)
        maxerrs={k:0 for k in ['full','BB','B0','B1','kS','w','w23','w0_23']};caps=[]
        for c in (0,1):
            p=f'chain{c}_';lk=[(tuple(k[:4]),int(k[4])) for k in d[p+'lkeys']];pk=[(tuple(k[:4]),int(k[4]),int(k[5])) for k in d[p+'pkeys']]
            assert lk==m.lkeys and pk==m.pkeys
            for i in range(len(d[p+'all_sample_steps'])):
                U=dict(zip(lk,d[p+'all_sample_U'][i]));Z=dict(zip(pk,d[p+'all_sample_Vaux'][i]));P=m.plaqs(U);beta=d[p+'beta_array'][0];mass=d[p+'bridge_mass_array'][0]
                assert np.isfinite(m.gauge_log(P,Z,beta));caps.append(max(np.linalg.norm(x-m.I2,2) for x in P.values()));assert caps[-1]<1/120
                D,*_=m.build(U);a=m.obs(U,D,mass,beta)
                for k in maxerrs:
                    arr=d[p+'all_sample_'+('weights' if k=='w' else k)][i]; err=np.max(abs(a[k]-arr));maxerrs[k]=max(maxerrs[k],float(err));assert np.allclose(a[k],arr,rtol=1e-8,atol=1e-20), (stem,c,i,k,err)
        print(stem,'all 10 snapshots reconstructed; max observed plaquette cap',max(caps),'max source/weight discrepancies',maxerrs,flush=True)
