import center_check as g
L={(6,14,18,18),(16,18,14,18),(28,18,18,14),(32,18,18,18),(18,18,18,18),(8,18,18,18)}
assert all(x in g.c for x in L)
R={(24-t) % 36 for t,*xyz in L}
assert R<=set(g.ts)
assert len(L)==6
print('six promoted coordinates belong to exact disjoint-plaquette center family')
