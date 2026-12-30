#!/usr/bin/env python3
"""Losslessly deduplicate exact state arrays; preserve all repeated states via ids."""
import argparse, hashlib, numpy as np
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('input');p.add_argument('output');a=p.parse_args()
z=np.load(a.input,allow_pickle=False);keys=('U','Vaux','Aev');state={};ids=np.empty(z['tags'].shape,dtype=np.int64);uniques=[]
for ix in np.ndindex(ids.shape):
 arrays=tuple(z[k][ix] for k in keys);raw=tuple(x.tobytes() for x in arrays)
 if raw not in state:state[raw]=len(uniques);uniques.append(arrays)
 ids[ix]=state[raw]
packed={k:np.stack([v[j] for v in uniques]) for j,k in enumerate(keys)}
np.savez_compressed(a.output,**packed,ids=ids,**{k:z[k] for k in z.files if k not in keys})
q=np.load(a.output,allow_pickle=False)
for k in keys:
 restored=q[k][q['ids']];assert restored.dtype==z[k].dtype and restored.shape==z[k].shape and restored.tobytes()==z[k].tobytes()
for k in z.files:
 if k not in keys:assert q[k].dtype==z[k].dtype and q[k].tobytes()==z[k].tobytes()
print('EXACT arrays retained',len(uniques),'unique/',ids.size,'state instances; SHA256',hashlib.sha256(Path(a.output).read_bytes()).hexdigest())
