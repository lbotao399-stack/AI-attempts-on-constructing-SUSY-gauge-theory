from free import *
V=N**3
# Exact Haar class moments, normalized in native S3 class coordinate x.
polys=[[F(1)],[F(0),F(2)]]
for _ in range(2,13):
 p=[F(0)]+[2*x for x in polys[-1]]
 for j,x in enumerate(polys[-2]):p[j]-=x
 polys.append(p)
def weakchi(l):
 ans=P(0)
 for j,x in enumerate(polys[l]):ans=plus(ans,sc(weak(j),x))
 return ans
co={r:weakchi(r) for r in range(0,13)}
assert all(co[i]==(0,0) for i in (1,3,5,7,9,11))
assert co[0][0]>0 and co[2][1]<0 and co[4][0]>0
ratio=div(co[0],sc(co[2],-1))
M=2**20
E=40*V+4+N*(114*V+1)
# For >=2^20 irreps, j=ceil((m-4)/6) >= m/7, j>=2^17, factorized K^16 <=2^-29m.
assert (M-4)*7>=6*M and M>=7*2**17
assert 16*13>=7*29
assert 2*V*21 < M
tail_bits=28*M-E-1
assert tail_bits>17_000_000
print(json.dumps(dict(original_N=N,magnetic_t=[4,5,6],static_l2_sign="negative",static_l4_sign="positive",weak_char_coefficients_display={r:list(map(float,co[r])) for r in (0,2,4,6,8,10,12)},a0_over_minus_a2=list(map(float,ratio)),max_native_site_Fock_label=4,number_incident_spatial_links=6,shared_same_law_normalized_envelope_bits=E,simultaneous_max_charge_cutoff=M,normalized_static_series_tail_abs_lt="2^-"+str(tail_bits),one_or_full_earlier_line_product_allowed=True,ambient_sector_values=False),indent=2))
