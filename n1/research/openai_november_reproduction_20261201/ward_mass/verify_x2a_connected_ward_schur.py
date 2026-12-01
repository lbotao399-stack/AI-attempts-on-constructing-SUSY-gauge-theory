"""Replay complete actual N=36 conditional Wilson fields, not physical Haar."""
from pathlib import Path
import json
base=Path(__file__).parent
names=["thermal_even_lower_cap_receipt.json","thermal_even_lower_cap_other_receipt.json"]
U,V=[json.loads((base/n).read_text()) for n in names]
p=U["prime"]
assert (U["N"],U["t"],p,U["integer_mass_numerator"])==(36,12,100007857,-1)
assert all(V[k]==U[k] for k in ["N","t","prime","integer_mass_numerator"])
m=-pow(2592,-1,p)%p
def plus(a,b):return tuple((x+y)%p for x,y in zip(a,b))
def mul(a,v):return tuple(a*x%p for x in v)
def det(a,b):return (a[0]*b[1]-a[1]*b[0])%p
def read(A,k,n):
    row=tuple(t[n] for t in A[k])
    return tuple(reversed(row)) if k=="Dchi_hat" else row
def summed(k,n):
    return plus(read(U,k,n),read(V,k,n))
c,d,t=[summed(k,0) for k in ("chi_hat","Dchi_hat","tau_hat")]
cm,dm,tm=[summed(k,1) for k in ("chi_hat","Dchi_hat","tau_hat")]
W=det(c,d); Wm=(det(cm,d)+det(c,dm))%p
P=det(t,d); Pm=(det(tm,d)+det(t,dm))%p
F=2*P*pow(W,-1,p)%p
T=2*det(c,t)*pow(W,-1,p)%p
J=2*(Pm*W-P*Wm)*pow(W,-2,p)%p
assert J==46708553
row=lambda A,n:plus(mul(2,read(A,"tau_hat",n)),
                   plus(mul(-F,read(A,"chi_hat",n)),mul(-T,read(A,"Dchi_hat",n))))
assert plus(row(U,0),row(V,0))==(0,0)
Rprime=plus(row(U,1),row(V,1))
assert det(Rprime,d)*pow(W,-1,p)%p==J
# Derivation in complete Ward-defect coordinates plus explicit scalar contact.
b=plus(mul(2,t),plus(mul(-1,d),mul(-m,c)))
bm=plus(mul(2,tm),plus(mul(-1,dm),plus(mul(-m,cm),mul(-1,c))))
u=det(b,d)*pow(W,-1,p)%p
assert (m+u)%p==F
assert (1+(det(bm,d)+det(b,dm)-u*Wm)*pow(W,-1,p))%p==J
# Wrong scalar Ward contact gives an extra apparent +1 even after exact projection.
assert (1+(det(plus(bm,c),d)+det(b,dm)-u*Wm)*pow(W,-1,p))%p==(J+1)%p
# The sea term survives for the physically distinct (same Wilson action) fields,
# despite the zero *summed* residual and vanishing disconnected term.
sea=plus(mul(U["logPf_mass_derivative"],row(U,0)),mul(V["logPf_mass_derivative"],row(V,0)))
sea_J=det(sea,d)*pow(W,-1,p)%p
assert sea_J!=0 and (J-sea_J)%p==65532902
# A common positive normalization changes no projected derivative; any common
# formal scalar factor has derivative multiplying the zero-mean source.
assert plus(Rprime,mul(791,plus(row(U,0),row(V,0))))==Rprime
print(json.dumps({"full_actual_N":36,"physical_gluino_cut_separation":12,
   "completed_distinct_thermal_pairs":[U["paired_momenta"],V["paired_momenta"]],
   "actual_same_mass_modulus":p,"same_mass_projected_slope_modp":J,
   "sea_response_projection_modp":sea_J,"omit_sea_slope_modp":(J-sea_J)%p,
   "wrong_contact_slope_modp":(J+1)%p,"fixed_field_pair_not_physical_Haar":True},sort_keys=True))
