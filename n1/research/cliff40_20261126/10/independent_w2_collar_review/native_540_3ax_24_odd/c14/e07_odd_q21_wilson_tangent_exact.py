from pathlib import Path
exec(Path('e07_odd_q21_rules.py').read_text().split('# The actual common nonaxial')[0])
assert sum(x*x for x in b)==64
for case in (1,2):
 for qv in ((F(1),F(0),F(0),F(0)),(F(1,2),)*4):
  ep=F(1,1000)
  def eval_at(h):
   p0=((1-h*h)/(1+h*h),2*h/(1+h*h),F(0),F(0))
   t=I
   for e,di in zip(*this[0]):
    v=native(e,qv,case)
    if e==probe:v=mul(p0,v)
    if di<0:v=cj(v)
    t=mul(t,v)
   return 8*t[0]
  d=sum(x*y for x,y in zip(b,qv))
  assert (eval_at(ep)-eval_at(-ep))/(4*ep)==d/(1+ep*ep)
  print('exact original Wilson insertion Cayley control case',case,'q',qv,'unit-angle slope',d)
print('true Wilson factor local uniform directional cap <=8. No Green/clover term included.')
