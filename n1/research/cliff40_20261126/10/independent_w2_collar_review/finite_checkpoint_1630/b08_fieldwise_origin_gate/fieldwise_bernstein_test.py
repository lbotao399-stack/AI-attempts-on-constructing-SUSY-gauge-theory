from fieldwise_bernstein import *
import sys,io,runpy,contextlib,copy
if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
def pc(a):return {'mono':a,'remainder':0}
def table(**a):return {k:pc(a.get(k,[0])) for k in MARKS}
def packet(t):
 return {'scope':'N6_AP_POINTWISE_ONLY','field':'synthetic','deck':'magnetic','mass_cell':[0,1],
 'origins':{k:copy.deepcopy(t) for k in ORIGINS},'P':pc([1])}
# Both endpoints positive, middle strictly negative: whole cell must abstain.
p=packet(table(chi0=['3/20',-1,1],T1=[1],S0=[1]))
assert run(p,4)['D_sign']=='UNKNOWN'
p2=packet(table(chi0=[1],T1=[1],S0=[1]));p2['P']=pc([-1,2])
assert run(p2)['D_sign']=='POSITIVE' and run(p2)['B_over_D'] is None
p3=packet(table(chi0=[1],T1=[1],S0=[1]));p3['origins']['111']=table(chi0=[-4],T1=['-1/4'],S0=[1]);p3['origins']['126']=copy.deepcopy(p3['origins']['111'])
assert run(p3)['D_raw']==['-9/16','-9/16']
p4=copy.deepcopy(p)
del p4['origins']['126']
try:run(p4);raise AssertionError('accepted missing origin')
except ValueError:pass
# Real original N6 field, prior fixed high-mass native clover/hopping fixture.
with contextlib.redirect_stdout(io.StringIO()):
 u=runpy.run_path('native_magnetic_slice.py')
q=u['q']; inv=u['inv']; clover=u['clover']; coords=u['PTS']
f0=(0,0,0,0); native=[]
for s in (1,-1):
 g={((0,0,1,0),1):q,((2,0,1,0),1):q if s>0 else inv(q)}
 for j in (21,111,126):
  G=clover(coords[j],g)
  assert coords[j][0]==0 and all(G[k]==(0,0,0) for k in ((1,2),(1,3),(2,3)))
 big,low=517**7776,508**7776 # Weyl/norm for μ∈[512,513], oriented charge positivity.
 a=F(low,513**3)*(F(8,25)-F(32,127));b=3*big
 p=packet(table());p['field']='N6-original-two-link-high-mass-'+str(s);p['mass_cell']=[508,509];p['P']=pc([[str(low),str(big)]])
 p['origins']['0']={k:pc([[str(-b),str(b)]]) for k in MARKS}
 p['origins']['0']['chi0']=pc([[str(a),str(b)] if s>0 else [str(-b),str(-a)]])
 z=run(p)
 x=list(map(F,z['raw_averaged_marks']['chi0']))
 assert (x[0]>0 if s>0 else x[1]<0) and z['D_sign']=='UNKNOWN' and z['B_over_D'] is None
 native.append(dict(sink_inverse=s<0,raw_chi0_sign=sgn(x),P=z['P_sign'],D=z['D_sign'],B=z['B_sign'],ratio=z['B_over_D']))
print(json.dumps(dict(controls='endpoint interior root; vacuum zero; origin before determinant; missing native origin',
native_cell=[508,509],native=native,
scope='same field four native origins, no integrated signs'),indent=2))
