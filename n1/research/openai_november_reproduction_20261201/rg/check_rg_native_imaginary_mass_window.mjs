// Exact polynomial checks: imaginary Pfaffian trace identity and angular removal.
// A 4 by 4 skew lift [0 X; -X^T 0] has oriented Pfaffian det X.
const ck=x=>{if(!x)throw Error("exact check")};let checks=0;
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],add=([a,b],[c,d])=>[a+c,b+d],sc=([a,b],r)=>[a*r,b*r];
const eq=([a,b],[c,d])=>a===c&&b===d;
for(let a=2n;a<=5n;a++)for(let d=2n;d<=5n;d++)for(let b=-2n;b<=2n;b++)for(let t=-3n;t<=3n;t++)for(let v=-2n;v<=2n;v++)for(let w=-2n;w<=2n;w++){
 const X=[a,t*v],Y=[d,t*w],P=add(mul(X,Y),[b*b,0n]); // off-diagonal b,-b
 const P1=add(mul([0n,v],Y),mul(X,[0n,w])),P2=[-2n*v*w,0n];
 const tr=add(sc(Y,v),sc(X,w));
 const tr2=add(add(sc(mul(Y,Y),v*v),sc(mul(X,X),w*w)),[-2n*b*b*v*w,0n]);
 ck(eq(P1,mul([0n,1n],tr)));checks++;
 ck(eq(add(mul(P2,P),sc(mul(P1,P1),-1n)),tr2));checks++;
 ck(eq(add(mul(add(X,[-1n,0n]),add(Y,[-2n,0n])),[b*b,0n]),add(add(add(P,sc(Y,-1n)),sc(X,-2n)),[2n,0n])));checks++;
 ck(P[0]*P[0]+P[1]*P[1]>0n);checks++;
}
console.log(checks+" exact accretive polynomial identities (trace, contact, removal and no-zero fixtures)");