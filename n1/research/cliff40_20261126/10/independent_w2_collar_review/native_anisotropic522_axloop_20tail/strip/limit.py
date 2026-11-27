from cube import *
def rlower(gamma):
  z,r=series(F(25,16),gamma/2)
  zz,rr=series(F(25,16),gamma)
  c=raw(z,[1])
  M=(raw(zz,[1])+rr)/(c-r)**2
  L=12
  # Group-annulus K=chi basis and |chi_l|<=d_l.
  # Parseval: d² a_l^4 = c_l^4/(d² c0^4), use d^-2 tail and M².
  tail=M**2/(L+1)
  terms=[]
  for l,q in enumerate(char(L+1)):
    if l==0:continue
    a=(abs(raw(z,q))+r*(l+1))/((l+1)*(c-r))
    a=F((a*10**24).__ceil__(),10**24)
    terms.append((l+1)**2*a**4)
  # Sharper tail by sum all c_l^2 <=M rather than individual.
  tail=M**2/(L+2)**2
  R=sum(terms)+tail
  cap=1-R
  assert 0<cap<1
  Ln=-ln(1/cap)[1]
  return ln(c-r)[0], Ln, R
a,b,r=rlower(F(70,43))
floor17=(86*a+17*b)/140
a,b,rinf=rlower(F(8,5))
floorinf=(5*a+b)/8
s=F(25,16)
PA= newp8+Clo
target=F(13517,10000)
print(json.dumps(dict(gamma17='70/43',strip17_positive_annular_error_upper=float(r),strip17_method_pressure_upper_floor=float(floor17),strip17_secant_certificate_ceiling_with_fixed_p0=float((PA-floor17)/s),infinite_strip_error_upper=float(rinf),infinite_strip_method_pressure_upper_floor=float(floorinf),infinite_strip_secant_certificate_ceiling_with_fixed_p0=float((PA-floorinf)/s),needed_aux_upper_for_gate=float(PA-s*target)),indent=2))
assert floor17>F('3.18909474958') and floorinf>F('3.17752839697')
assert (PA-floor17)/s<F('.863634') and (PA-floorinf)/s<F('.871036')
assert PA-s*target<F('2.42649029948')
