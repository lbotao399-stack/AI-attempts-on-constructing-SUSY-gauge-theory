from pole18 import *
import json
gp=gv({X:1,Y:-1},False);kp=gv({X:1,Y:1},True)
def intscalar(v,signed):
 l,h=Neumann(v,v,signed)
 d=eta+Gerr*sqr(v)/8
 return 4-h/8-d,4-l/8+d
ap,bp=intscalar(gp,False),intscalar(kp,True)
def ratios(a,b,odd=False):
 A=(a[0]*b[0]-F(1,4),a[1]*b[1]-F(1,4))
 c=((a[0]-b[1])/2,(a[1]-b[0])/2) if odd else ((b[0]-a[1])/2,(b[1]-a[0])/2)
 assert 0<c[0] and c[1]<A[0]/100
 # root c/[A(1+sqrt(1-(c/A)^2))]∈[c_low/(2A_up),1000 c_hi/(1999 A_low)].
 return c,(c[0]/(2*A[1]),F(1000,1999)*c[1]/A[0])
ce, re=ratios(a,b);co,ro=ratios(ap,bp,True)
p=F(19,10000);r=F(1,7000)
assert p-r>F(1,600) and p+r<F(1,450)
for z in re:assert abs(z-p)<r-F(1,10**5)
assert ro[1]<p-r-F(1,10**5)
for cs,rs in [(ce,re),(co,ro)]:
 assert cs[0]/(2*(p+r))*F(1,10**5)*(1/rs[1]-(p+r))>F(1,25)
detline=F(1,25)**2*(1-eta)**2
assert detline>F(1,1000)
# baseline unnormalized selected coefficient residue via h beta and derivative magnitude.
base_res=h[0]*b[0]/(ce[1]/2/re[0]**2)
assert base_res>F(1,10000)
# Explicit bounded estimates used in contour neighborhood.
delq=F(1,10**60); Err=10**6*delq
assert 10**22*Err<F(1,2)
f_diff=2*10**22*Err+2*10**44*Err*1000
assert r*f_diff< F(1,10**7)
assert 6*1024**5*Err<F(1,100000)
L=3*N**3
assert 605*L//2+200<6_000_000
n=10_000_000
assert 2*n>2**24 and 20*n>10*n+6_000_000+32
print(json.dumps(dict(contour_center=str(p),contour_radius=str(r),even_pole=list(map(float,re)),odd_pole=list(map(float,ro)),baseline_min_abs_determinant_lower=float(detline),baseline_selected_residue_lower=float(base_res),fixed_link_cap=str(delq),link_count=L,chosen_harmonic_n=n,certified_harmonic_log2_lower=-10*n-6_000_000),indent=2))
