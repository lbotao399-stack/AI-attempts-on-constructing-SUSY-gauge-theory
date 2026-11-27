import center_check as g
L={(6,14,18,18),(16,18,14,18),(28,18,18,14),(32,18,18,18),(18,18,18,18),(8,18,18,18),(6,18,12,20),(8,12,20,14),(16,14,20,22),(18,22,20,14),(28,14,24,24),(30,24,14,18),(32,20,24,12),(18,18,12,24),(18,24,18,20),(30,18,22,20),(28,20,14,22),(16,22,18,20),(6,16,24,22),(8,22,20,24),(28,12,16,18),(32,24,16,20)}
assert all(x in g.c for x in L)
R={(24-t) % 36 for t,*xyz in L}
assert R<=set(g.ts)
assert len(L)==22
print('twentytwo promoted coordinates belong to exact disjoint-plaquette center family')
