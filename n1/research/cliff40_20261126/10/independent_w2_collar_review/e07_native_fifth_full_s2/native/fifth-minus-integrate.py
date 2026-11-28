import json
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
pins=[('11','1ba79677adcf6e371742340205d7b584437043fce9f1836961deef8f030f826b'),
 ('10','e1c67065d9854da6deb53cc8521c71ac1db5b57d1bfefe27df6035386f5a7c47'),
 ('01','f8ebb3a36b5a02b0d37a821f67de70b1d4af49acbf34ed52b29ad2a1ba68ded7'),
 ('00','0d678e2c562c56b28f0057e936a883bb3a3ee6d48ccbfca2752ab8a885f33d4a')]
A=[]
for key,pin in pins:
 p=Path('allw-block'+key+'-integrate.py')
 assert sha256(p.read_bytes()).hexdigest()==pin
 s=p.read_text();s=s[:s.index('\nper=[]')]
 s=s.replace('mat=[[[None','lam=[si(v,(-1)**n) for n,v in enumerate(lam)]\nmat=[[[None')
 q={}
 exec(compile(s,str(p),'exec'),q)
 J,ie,norm,i_rad=q['combine'](range(21))
 H=F(q['prior']['uniform_abs_N20_tail_exact'])
 l,h=J.l-H,J.h+H
 row=dict(block=key,raw_interval=[str(l),str(h)],display=[float(l),float(h)],row_l1_display=float(norm),physical_data_radius_display=float(i_rad),inverse_repair_display=float(ie),tail_display=float(H))
 A.append(row); print(json.dumps(row),flush=True)
l=sum(F(x['raw_interval'][0]) for x in A);h=sum(F(x['raw_interval'][1]) for x in A)
out=dict(status='ALL_710_ACTUAL_OPPOSITE_EXPOSED_CENTRE_NATIVE_WILSON_SECTOR',spectator='U0(t=0,x=e1)=-I',coupling='exp(-8 Re(w s q^-1)), all native same otherwise',
 physical_unrelated_scalar_relative='exp(-48)',raw_postr_and_all_other_active_integrations_exact=list(map(str,[l,h])),
 raw_interval_display=list(map(float,[l,h])),other_spectators_frozen=True,whole_SU2_exposed_field_not_claimed=True)
print(json.dumps(out),flush=True)
