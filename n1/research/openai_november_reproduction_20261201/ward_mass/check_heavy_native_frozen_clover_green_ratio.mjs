
const S=10n**60n, cn=x=>[BigInt(x)*S,BigInt(x)*S], lo=(a,b)=>[a*S/b,(a*S+b-1n)/b];
const a=(x,y)=>[x[0]+y[0],x[1]+y[1]], m=(x,y)=>[x[0]*y[0]/S,(x[1]*y[1]+S-1n)/S],
 d=(x,y)=>[x[0]*S/y[1],(x[1]*S+y[0]-1n)/y[0]], sc=(v,x)=>m(cn(v),x);
const at=lo(5n,7n),ps=m(at,at);let h=at,B=cn(0);
for(let j=0;j<260;j++){B=a(B,d(h,cn(2*j+1)));h=m(h,ps);}
B=sc(16,a(B,[0n,5n]));const beta=B,s=sc(2,B),sq=m(s,s),q=d(sq,cn(4));
function bessAll(x,D){
 const q=d(m(x,x),cn(4)),half=d(x,cn(2)),out=[];let seed=cn(1);
 for(let i=0;i<=D;i++){
  if(i>0)seed=d(m(seed,half),cn(i));
  let su=seed,t=seed;
  for(let j=1;j<=240;j++){t=d(m(t,q),cn(j*(j+i)));su=a(su,t)}
  t=d(m(t,q),cn(241*(241+i)));out.push(a(su,[0n,2n*t[1]]));
 }
 return out;
}
const J=127,ib=bessAll(beta,J+1),is=bessAll(s,J+2),fac=d(cn(2),m(beta,cn(36**4))),inv2=d(cn(1),sq),inv3=d(inv2,s);
function run(which){const w=[];
for(let k=2;k<=J+1;k++){
 const u=which==='adjoint' ? sc(2*k,a(m(inv2,is[k+1]),sc(k-2,m(inv3,is[k])))) : sc(2*k,m(inv2,is[k]));
 w[k]=m(d(cn(k*k-1),cn(3)),m(u,u));
}
let F=cn(0),A=cn(0),FH=cn(0),Alo=cn(0);
const nu=18150;
for(let k=2;k<=J;k++){
 const gg=m(w[k],d(cn(nu),cn(nu+k*k))), kk=m(w[k],m(ib[k],fac));
 F=a(F,gg); A=a(A,kk); if(k>8)FH=a(FH,gg);else Alo=a(Alo,kk);
}
const tail=d(sc(32,w[J+1]),cn(31));
F=a(F,[0n,tail[1]]); A=a(A,[0n,tail[1]]); FH=a(FH,[0n,tail[1]]);
let W=cn(0),W2=cn(0);
for(let k=2;k<=J;k++){W=a(W,w[k]);W2=a(W2,sc(k*k-1,w[k]));}
W=a(W,[0n,tail[1]]);W2=a(W2,[0n,d(sc(16*(128*128-1),w[J+1]),cn(15))[1]]);
const d2avg=d(W2,W),UoverA=d(W,A),loss=d(d2avg,cn(6*55*55));
const capMassLo=d(cn(2*7),cn(3*22*56**3));
const capMassUp=m(d(cn(200),cn(3*314*55**3)),a(cn(1),d(cn(1),cn(36**4))));
const lowerPref=cn(1)[0]-lo(1n,3n*55n**2n)[1]-lo(15n,2n*55n**2n)[1]-loss[1]-d(cn(2),cn(36**4))[1];
const signedLo=m(m(capMassLo,[lowerPref,lowerPref]),UoverA),signedUp=m(capMassUp,UoverA);
const ratio=d(F,A), hi=d(FH,F), cap=d(a(d(sc(9,Alo),cn(10000)),d(sc(268,FH),cn(100000000))),A);
const show=y=>y.map(i=>Number(i)/Number(S));
if(s[1]>29n*S||ratio[0]<=0n||cap[1]>S/500n||signedLo[0]<=0n||signedUp[1]>=S/1000n)throw Error("benchmark cap");
console.log({which,beta:show(beta),s:show(s),ratio:show(ratio),hi:show(hi),cap:show(cap), d2avg:show(d2avg), signed:[show(signedLo)[0],show(signedUp)[1]],F:show(F),A:show(A),rangeRatio:ratio.map(String),rangeCap:cap.map(String)});
}
run('fundamental');run('adjoint');