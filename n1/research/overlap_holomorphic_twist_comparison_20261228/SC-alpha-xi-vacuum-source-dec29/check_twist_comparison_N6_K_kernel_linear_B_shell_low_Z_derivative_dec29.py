from pathlib import Path
from hashlib import sha256
source=Path("check_twist_comparison_N10_formal_marked_Massey_benchmark_dec29.py").read_bytes()
assert sha256(source).hexdigest()=="5efc073256b8145e04c9b20efb249fec2d7a06be4465d45b8d0f757b307506f8"
src=source.decode();exec(src[:src.index('Y0=mul(B,S)')])
def Aop(w,i):
 out=[]
 for(e,o),v in w.items():
  for k,t in enumerate(o):
   if t[i]:
    a=list(t);a[i]-=1
    out.append(mono(e=e+(tuple(a),),o=o[:k]+o[k+1:],c=v*t[i]*(-1)**k))
 return add(*out)
def Ascalar(w):return add(Aop(w,0),Aop(lowering(w),1))
xx=(1,0);yy=(0,1);uu=(2,0);zz=(1,1);vv=(0,2)
Z111=dot(xx,uu)
Z112=sc(add(dot(yy,uu),sc(dot(xx,zz),2)),F(1,3))
Z122=sc(add(dot(xx,vv),sc(dot(yy,zz),2)),F(1,3))
U=add(dA(Z111,(0,2)),sc(dA(Z112,(1,1)),-2),dA(Z122,(2,0)))
assert not raise_(U)
assert Ascalar(U)==sc(L,4)
assert Ascalar(delta(U))==sc(K,8)
assert add(d(U,1),sc(d(lowering(U),0),-1))==sc(r,2)
assert delta(L)==sc(K,-2)
print("PASS low translated Z_v spin-half U, A(U)=4L, A(δU)=8K, curl U=2R")
print("Original signed shell r=-1/2 gives C(U)=-R; exact K kernel correction +b R/8 in moving shell source.")
