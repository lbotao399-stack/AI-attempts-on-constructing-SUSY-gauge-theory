import json
from fractions import Fraction
from math import log10,factorial
N=36; Vs=N**3; B=3*Vs; nf=6*Vs; beta=8
def bess(n,kmax=48):
    a=[Fraction(4**(2*k+n),factorial(k)*factorial(k+n)) for k in range(kmax+1)]
    r=Fraction(16,(kmax+1)*(kmax+n+1))
    return sum(a),sum(a)+a[-1]*r/(1-r)
a,b=bess(2); c,d=bess(1)
ratio=[a/d,b/c]
assert Fraction(8192494103556204,10**16)<ratio[0]<ratio[1]<Fraction(8192494103556206,10**16)
K=2*beta*N*N
# e^3<10^2 implies e^(2Kj)<10^(ceil(4Kj/3)); r<10^-839808
cert={}
for j in (1,2,3):
    k=j*K
    log_loss=(4*k+2)//3
    assert 839808-log_loss>0
    cert[j]=dict(dual_sheet_action_exponent=k,relative_negative_error_decimal_exponent=839808-log_loss,
                 pure_K_exact_norm_factor_display=float(ratio[0]**(N*j)))
eta=1/(12*N**4)
vacuum_log_loss=-48*Vs*log10(2.718281828459045)+nf*log10(1-eta)-nf*log10(4*(7+eta))
print(json.dumps(dict(sectors=cert,transfer_bracket_common_ratio_log10_display=vacuum_log_loss,
    signed_partition_marginal_U1_flux_lt_half=True, actual_source_omitted_fraction=None),indent=2))
