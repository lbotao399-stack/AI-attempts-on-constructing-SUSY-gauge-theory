// Standalone exact replay: rational Chebyshev-bound and harmonic reindex.
let checks=0;
const ck=x=>{if(!x)throw Error("check "+checks);checks++;};
const abs=x=>x<0n?-x:x;
const gcd=(a,b)=>b?gcd(b,a%b):abs(a);
function Q(a,b=1n){a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b;}const g=gcd(a,b);return [a/g,b/g];}
const add=([a,b],[c,d])=>Q(a*d+b*c,b*d);
const sub=([a,b],[c,d])=>Q(a*d-b*c,b*d);
const mul=([a,b],[c,d])=>Q(a*c,b*d);
const div=([a,b],[c,d])=>Q(a*d,b*c);
const p=([a,b],n)=>Q(a**BigInt(n),b**BigInt(n));
const lt=([a,b],[c,d])=>a*d<c*b;
const eq=([a,b],[c,d])=>ck(a===c&&b===d);
const fact=n=>{let f=1n;for(let i=2n;i<=BigInt(n);i++)f*=i;return f;};
function expBounds(x,m){
  let s=Q(0);for(let k=0;k<=m;k++)s=add(s,div(p(x,k),Q(fact(k))));
  const r=div(x,Q(m+2));ck(lt(r,Q(1)));
  return [s,add(s,div(div(p(x,m+1),Q(fact(m+1))),sub(Q(1),r)))];
}
const J=Q(72,5), n=35, half=Q(1,2);
ck(lt(Q(36),expBounds(Q(18,5),20)[0]));
const expArg=add(J,div(p(J,2),Q(4*(n+1))));
const first=mul(div(mul(Q(2),p(mul(J,half),n)),Q(fact(n))),expBounds(expArg,70)[1]);
const r=div(J,Q(2*(n+1))),den=sub(Q(1),r);
const tail=div(first,den);
ck(lt(tail,Q(1,500)));
const der=mul(first,add(add(div(Q(n*n),den),div(mul(Q(2*n),r),p(den,2))),div(mul(r,add(Q(1),r)),p(den,3))));
ck(lt(der,Q(5,2)));
ck(lt(div(add(J,Q(5,2)),sub(Q(1),Q(1,500))),Q(17)));
ck(lt(Q(6,7),p(Q(499,501),36)));
for(let L=1;L<=45;L++){
  let R=0, m=0;for(let l=0;l<=L;l++){R+=(l+1)**2;m+=(2*l+1)*(L-l+1);}
  ck(R===m);ck(R===(L+1)*(L+2)*(2*L+3)/6);
  if(L===34)ck(R===14910);
}
for(let i=-14;i<=14;i++) {
 const x=Q(i,14), y=mul(Q(2),x), T=[Q(1),x], U=[Q(1),y];
 for(let k=2;k<=34;k++){T[k]=sub(mul(y,T[k-1]),T[k-2]);U[k]=sub(mul(y,U[k-1]),U[k-2]);}
 eq(mul(Q(2),T[1]),U[1]);
 for(let k=2;k<=34;k++)eq(mul(Q(2),T[k]),sub(U[k],U[k-2]));
 const I=Array.from({length:35},(_,k)=>Q(37-k,k+1));
 for(let L=2;L<=34;L++){
  let a=I[0], b=Q(0);
  for(let k=1;k<=L;k++)a=add(a,mul(Q(2),mul(I[k],T[k])));
  for(let k=0;k<=L;k++)b=add(b,mul(sub(I[k],I[k+2]&&k+2<=L?I[k+2]:Q(0)),U[k]));
  eq(a,b);
 }
}
console.log(checks+" exact Chebyshev/harmonic checks");
