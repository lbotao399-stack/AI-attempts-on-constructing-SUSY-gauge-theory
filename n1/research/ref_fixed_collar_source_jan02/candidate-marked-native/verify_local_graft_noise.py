"""Independent numerical checks of the exact radial inequality; not proof."""
import mpmath as mp
mp.mp.dps=45
checks=0
for t in map(mp.mpf,['0.001','0.1','1','2','10','50','100','500']):
    # Stable split at 1/t and endpoints; all ratios use the same radial law.
    cuts=sorted(set([mp.mpf(0), min(2,1/t),min(2,10/t),mp.mpf(2)]))
    w=lambda r: mp.exp(-t*r)*mp.sqrt(r*(2-r))
    z=mp.quad(w,cuts)
    m=mp.quad(lambda r:r*w(r),cuts)/z
    assert m<=3/(2*t); checks+=1
    zhalf=mp.quad(lambda r:mp.exp(-t*r/2)*mp.sqrt(r*(2-r)),cuts)
    assert zhalf/z<=2**mp.mpf('1.5'); checks+=1
    for s in map(mp.mpf,['0.01','0.1','0.25','0.5','1','1.5','1.99','2']):
        a=s*s/2
        if a==2: tail=mp.mpf(0)
        else: tail=mp.quad(w, sorted(set([a]+[c for c in cuts if c>a])))/z
        assert tail<=2**mp.mpf('1.5')*mp.exp(-t*s*s/4); checks+=1
print(f'PASS: {checks} independent numerical radial moment, partition ratio and tail checks (45 digits); analytic proof is in note.')
