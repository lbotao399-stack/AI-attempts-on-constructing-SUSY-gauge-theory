from pathlib import Path
src=Path("check_twist_comparison_N10_formal_marked_Massey_benchmark_dec29.py").read_text()
exec(src[:src.index('Y0=mul(B,S)')])
def Lsame(w):
    out=[]
    for (e,o),v in w.items():
        for i,t in enumerate(o):
            out.append(mono(e=e+(t,),o=o[:i]+o[i+1:],c=v*(-1)**i))
    return add(*out)
HBZ=sc(Lsame(Z),2)
HBS=sc(Lsame(S),2)
HBSS=sc(Lsame(mul(S,S)),2)
assert HBZ==sc(P,4)
assert HBS==sc(C,-2)
assert HBSS==sc(SC,-4)
assert delta(P)==SC
assert not add(delta(HBZ),HBSS)
print("constant B-shell H(B,Z)=4P; H(B,S)=-2C; H(B,S²)=-4SC")
print("delta H(B,Z)+H(B,S²)=0 (formal exact)")
print("P linear combination",solve([PA,PB,PC],P))
print("PASS")
