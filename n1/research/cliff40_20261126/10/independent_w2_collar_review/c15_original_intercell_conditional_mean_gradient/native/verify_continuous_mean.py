from pathlib import Path
source=Path(__file__).with_name("geometry.py").read_text()
exec(compile(source,"geometry.py","exec"))
cn=Counter();wn=Counter();joint=Counter()
for x,a,b in ((x,a,b) for x in X for a in range(4) for b in range(a+1,4)):
    fs={(x,a),(step(x,a),b),(step(x,b),a),(x,b)}
    for e in fs&I:
        if fs&R:cn[e]+=1
        wn[e]+=len(fs&R)
        for f in fs&R:joint[e,f]+=1
assert Counter(cn[e] for e in I)=={0:48,1:160,2:528,3:576,4:304,5:96,6:16}
assert max(wn.values())==12 and max(joint.values())==1
g=F(4726,10000);eta=F(61,10000);d=F(2278,1000)
C=(1-d*eta/g)**-1
const=136*d*C*C*16/(2*g*g)
mx=d*16/(2*g*g)
sig2=F(1365,1000)*eta*eta*(const+96)*(mx+8)/4
assert sig2<F(369,100)**2
assert (F(13,1000)**2/(4*F(1013,1000)))<F(646,100000)**2
assert 12*F(1456,1000)**2/2<F(1272,100)
print('native Wilson histogram and unique cap pair actual face adjacency passed')
print('source mixed score SD bound',float(sig2)**.5,'<3.69; direct full intercell scalar angular gradient <12.72')
print('measured-vs-reference conditional mean drift per real intercell Y <.00646 times source SD')

