import center_check as g
L={(6,14,18,18),(16,18,14,18),(28,18,18,14),(32,18,18,18),(18,18,18,18),(8,18,18,18),(6,18,12,20),(8,12,20,14),(16,14,20,22),(18,22,20,14),(28,14,24,24),(30,24,14,18),(32,20,24,12),(18,18,12,24),(18,24,18,20),(30,18,22,20),(28,20,14,22),(16,22,18,20),(6,16,24,22),(8,22,20,24),(28,12,16,18),(32,24,16,20),(6,20,20,20),(8,24,24,18),(16,16,24,20),(30,12,20,18),(6,12,22,18),(16,24,22,14),(28,24,20,18),(32,12,24,20),(6,22,16,24),(16,24,18,18),(28,16,24,20),(32,18,16,24)}
assert all(x in g.c for x in L)
R={(24-t) % 36 for t,*xyz in L}
assert R<=set(g.ts)
assert len(L)==34
print('thirtyfour promoted coordinates belong to exact disjoint-plaquette center family')

TF=[(28,17,17,17),(6,19,23,17),(16,15,21,19),(30,21,15,21),(8,17,17,17),(18,17,17,17)]
TR=[((24-t-1)%36,x,y,z) for t,x,y,z in TF]
for chart in (TF,TR):
 bad={x[1:] for x in chart}
 neighbors={((x+1)%36,y,z) for x,y,z in bad}
 assert len(bad)==len(neighbors)==4 and not (bad&neighbors)
 tp=set()
 for U in chart:
  ps=set(g.plaq(U,0));assert len(ps)==6
  assert ps.isdisjoint(g.cpl) and ps.isdisjoint(tp)
  assert all(p not in ps for x,j in g.F for p in g.plaq(x,j))
  assert all(p[0][0] not in {35,0,10,11,12,13} for p in ps)
  tp |= ps
 print('disjoint temporal plaquettes',len(tp),'bad-to-good injective spatial matching',sorted(zip(sorted(bad),sorted(neighbors))))
