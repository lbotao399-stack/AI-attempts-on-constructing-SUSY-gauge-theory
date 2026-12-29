from pathlib import Path
from hashlib import sha256
source=Path("check_twist_comparison_N10_formal_marked_Massey_benchmark_dec29.py").read_bytes()
assert sha256(source).hexdigest()=="5efc073256b8145e04c9b20efb249fec2d7a06be4465d45b8d0f757b307506f8"
src=source.decode()
exec(src[:src.index('Y0=mul(B,S)')])
def triOdd(a,b,c):
 return add(*(mono(o=(a+(i,),b+(j,),c+(k,)),c=eps(i,j,k))for i,j,k in product(colors,repeat=3)))
Tvar=add(triOdd((2,0),y,y),sc(triOdd((1,1),x,y),-2),triOdd((0,2),x,x))
assert Tvar==sc(Z,-6)
assert delta(Tvar)==sc(mul(S,S),-6)
print("Qplus free projected scalar F_ij c^i c^j variation = -6 Z (unit F_ij->c_ij)")
print("delta Qplus variation = -6 S² ; nonzero exact")
