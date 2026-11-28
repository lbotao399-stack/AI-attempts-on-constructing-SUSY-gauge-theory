from fractions import Fraction as Q
import sys,json
ix=((0,0),(0,1),(1,0),(1,1),(2,0),(2,1))
labels=('Z','K','S','M','U','T')
u0=Q(-3,5); r=Q(1,320); eps=Q(4,5)*r+Q(3,10)*r*r
fac=(1,1,1,1,2,2)
def vec(d):
 assert len(d)==6
 return tuple(Q(a)/b for a,b in zip(d,fac))
def proper(n,d):
 # Total Taylor algebra quotient, using the single old physical partition.
 assert d[0]>0
 N=dict(zip(ix,n));D=dict(zip(ix,d));out={}
 for s,k in ix:
  out[s,k]=(N[s,k]-sum(D[i,j]*out[s-i,k-j] for i,j in ix[1:] if i<=s and j<=k))/d[0]
 return tuple(out[q] for q in ix)
def supply(data):
 assert set(data)=={'case','separator','ownership','law','partition_ids','events'}
 assert data['case'] in ('exact-control','physical-input')
 assert data['separator']==[5,3,8,3]
 L=data['law']; assert set(L)=={'reference','owner_marks','k','s','raw_scale','mass_partition_complete'}
 assert L['owner_marks']==15 and Q(L['k'])==1 and Q(L['s'])==0
 assert isinstance(L['reference'],str) and L['reference'] and L['raw_scale'] and L['mass_partition_complete'] is True
 assert data['ownership']=='old-995-factor-15-mark-no-p2-W-attachment'
 ids=data['partition_ids'];assert isinstance(ids,list) and ids and len(set(ids))==len(ids)
 Qall=[[Q(0)]*6 for _ in range(4)];seen=set();bins=[];atoms=[]
 for e in data['events']:
  tag=e['id'];assert tag not in seen and tag in ids;seen.add(tag)
  assert e['reference']==L['reference'] and e['raw_scale']==L['raw_scale']
  if e['kind']=='atom':
   assert set(e)=={'id','kind','u','raw','reference','raw_scale'}
   u=Q(e['u']);assert abs(u-u0)<=eps
   atoms.append(u)
   vv=vec(e['raw']);assert vv[0]>0
   values=[tuple(y*(u-u0)**j for y in vv) for j in range(4)]
  else:
   assert e['kind']=='bin' and set(e)=={'id','kind','interval','raw_centered_moments','reference','raw_scale'}
   lo,hi=map(Q,e['interval']);assert u0-eps<=lo<hi<=u0+eps;bins.append((lo,hi))
   assert len(e['raw_centered_moments'])==4
   values=list(map(vec,e['raw_centered_moments']));assert values[0][0]>0
   x,y=lo-u0,hi-u0
   for j in range(1,4):
    l,h=sorted([x**j,y**j])
    if x<=0<=y and j%2==0:l=Q(0)
    assert l*values[0][0]<=values[j][0]<=h*values[0][0]
  for j,v in enumerate(values): Qall[j]=[a+b for a,b in zip(Qall[j],v)]
 assert seen==set(ids)
 assert len(set(atoms))==len(atoms)
 for i,(l,h) in enumerate(bins):
  assert all(h<=l2 or h2<=l for l2,h2 in bins[i+1:])
  assert not any(l<=a<h for a in atoms)
 masses=proper(Qall[0],Qall[0]);assert masses==(1,0,0,0,0,0)
 D=[proper(v,Qall[0]) for v in Qall]
 return dict(status='arithmetic-only; physical provenance/completeness must be verified outside this calculator',case=data['case'],moments={label:[str(D[j][i]*fac[i]) for j in range(1,4)]for i,label in enumerate(labels)},old_raw_total=[str(x*y)for x,y in zip(Qall[0],fac)],integrated_normalized_jet_masses=list(map(str,masses)),partition_ids=ids)
def control():
 L=dict(reference='rational two-atom control',owner_marks=15,k='1',s='0',raw_scale='one common control scale',mass_partition_complete=True)
 A=lambda ide,x,raw:dict(id=ide,kind='atom',u=str(u0+Q(x)),raw=raw,reference=L['reference'],raw_scale=L['raw_scale'])
 # Log-jet S=0 for both, but local ss and k scores correlated. Unequal raw masses.
 items=[A('left',-Q(1,1000),[1,-1,0,0,-1,1]),A('right',Q(1,1000),[3,3,0,0,3,3])]
 D=dict(case='exact-control',separator=[5,3,8,3],ownership='old-995-factor-15-mark-no-p2-W-attachment',law=L,partition_ids=['left','right'],events=items)
 z=supply(D)
 assert z['moments']['Z'][0]=='1/2000'
 assert z['moments']['K'][0]=='3/4000'
 assert z['moments']['U'][0]=='3/4000'
 # Independently normalize each event at k,s before summing: all K/U radial
 # derivative moments become zero, despite strictly positive genuine outputs.
 D2={**D,'events':[dict(x)for x in items]}
 D2['events'][1]['reference']='wrong'
 try:supply(D2)
 except AssertionError:pass
 else:raise AssertionError('mixed normalizer not rejected')
 D3={**D,'events':items[:1]}
 try:supply(D3)
 except AssertionError:pass
 else:raise AssertionError('missing declared event not rejected')
 right=items[1];x=Q(right['u'])-u0
 rb={k:right[k] for k in ['id','reference','raw_scale']}
 rb.update(kind='bin',interval=[str(Q(right['u'])-Q(1,10000)),str(Q(right['u'])+Q(1,10000))],raw_centered_moments=[[str(Q(y)*x**j)for y in right['raw']] for j in range(4)])
 zbin=supply({**D,'events':[items[0],rb]})
 assert zbin['moments']==z['moments']
 return dict(executed=z,mixed_bin_and_atom_agrees=True,independent_normalization_wrong_K_U='0,0',actual_physical_moments_produced=False)
print(json.dumps(supply(json.load(open(sys.argv[1]))) if len(sys.argv)>1 else control(),indent=2))
