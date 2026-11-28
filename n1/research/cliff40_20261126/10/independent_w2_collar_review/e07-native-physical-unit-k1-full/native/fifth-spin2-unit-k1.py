"""Native unit k=1 exact fixed-source receiver, with immutable k=0 engine."""
from pathlib import Path
from hashlib import sha256
p=Path('fifth-spin2-unit-k0.py')
assert sha256(p.read_bytes()).hexdigest()=='a0da96bb289c9f3d23f9faa563f166a1fcd95f9be9b700217ccb4fdd848d7c33'
s=p.read_text()
s=s.replace('fifth-spin2-unit-radial-rule.json','fifth-spin2-unit-k1-radial-design.json').replace('2efb21687d5a5e39bb405e88d98830793abbe2c04f2a4fadb7856d3f7bf4a6b6','2f5df705468e373b605384a632ea73c1676eb1084fb826d1e5c797bf155c881b')
i=s.index('def deck(k):'); j=s.index('arg=argparse',i)
s=s[:i]+'''def deck(k):
 a=radial[k]; out=[]
 for x,w in zip(a['nodes_squared_exact'],a['unfolded_gauss_weights_exact']):
  r=iv.sqrt(ri(x)); wt=ri(w)
  if a['source_radial_fold_divide_by_sqrt_zi']:wt=wt/r
  assert r.a>0 and wt.a>0
  out.append((r,wt))
 return out
'''+s[j:]
s=s.replace('a.last<=896','a.last<=1536').replace('product(range(2),range(2),range(2),range(4),range(4),range(7))','product(range(3),range(2),range(2),range(4),range(4),range(8))')
s=s.replace('phi=2*iv.pi*it/7','phi=2*iv.pi*it/8').replace("Uv=prod(prod([qs]+[-z for z in q[1:]],w0),s)[1:]","UZ=prod(prod([qs]+[-z for z in q[1:]],w0),s); U0,Uv=UZ[0],UZ[1:]")
s=s.replace('wg[ivv]/7*','wg[ivv]/8*U0*').replace('NATIVE_K0_DIRECTED_SHARD','NATIVE_K1_DIRECTED_SHARD')
assert '*U0*' in s and '/8' in s
exec(compile(s,str(p),'exec'),globals())
