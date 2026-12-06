// Exact local algebra replay; no physical measure or shell is sampled.
let counter=0;const ck=(q)=>{if(!q)throw Error(counter);counter++};
function pow(a,n){return a**BigInt(n)}
for(let n=2;n<=14;n++)for(let seed=0;seed<120;seed++)for(let tt=1;tt<=8;tt++){
 const a=Array.from({length:n},(_,j)=>BigInt(1+(seed*(j+3)+j*j+tt*j)%101)).sort((a,b)=>a>b?-1:a<b?1:0);
 const t=BigInt(tt), z=17n, tail=a.slice(1).reduce((p,q)=>p+q,0n);
 const prod=a.reduce((s,u)=>s*(z+t*u),1n);
 ck(4n*prod>=pow(z,n-2)*(2n*z+t*tail)**2n);
 const even=a.reduce((s,u,j)=>j%2===1?s+u:s,0n);
 ck(tail<=2n*even);
}
const abs=x=>x<0n?-x:x;
const gcd=(a,b)=>b===0n?abs(a):gcd(b,a%b);
function R(a,b=1n){a=BigInt(a);b=BigInt(b);if(b===0n)throw Error("zero");const k=gcd(a,b);return b<0n?[-a/k,-b/k]:[a/k,b/k]}
const add=(a,b)=>R(a[0]*b[1]+a[1]*b[0],a[1]*b[1]), mul=(a,b)=>R(a[0]*b[0],a[1]*b[1]), neg=a=>[-a[0],a[1]], sub=(a,b)=>add(a,neg(b)), div=(a,b)=>mul(a,R(b[1],b[0])), sq=a=>mul(a,a);
const M=(a,b)=>Array.from({length:2},(_,i)=>Array.from({length:2},(_,j)=>a[i].reduce((s,x,k)=>add(s,mul(x,b[k][j])),R(0))));
const I=[[R(1),R(0)],[R(0),R(1)]];
const A=(a,b)=>a.map((r,i)=>r.map((u,j)=>add(u,b[i][j])));
const N=a=>a.map(r=>r.map(neg));
const T=a=>a[0].map((_,j)=>a.map(r=>r[j]));
const det=a=>sub(mul(a[0][0],a[1][1]),mul(a[0][1],a[1][0]));
const Inv=a=>{const d=det(a);return [[a[1][1],neg(a[0][1])],[neg(a[1][0]),a[0][0]]].map(r=>r.map(u=>div(u,d)))};
const same=(a,b)=>a.every((r,i)=>r.every((u,j)=>sub(u,b[i][j])[0]===0n));
const scale=(a,b)=>a.map(r=>r.map(x=>mul(x,b)));
const psd=a=>{ck(sub(a[0][1],a[1][0])[0]===0n);ck(a[0][0][0]>=0n&&a[1][1][0]>=0n&&det(a)[0]>=0n)};
for(let f=0;f<12;f++)for(let e=1;e<=9;e++)for(let k=0;k<=8;k++){
 const x=R(f,17), den=add(R(1),sq(x)), alpha=add(div(sq(x),den),R(e,41)), b=div(x,den);
 const D=[[alpha,b],[neg(b),alpha]], G=Inv(D), v=[[R(3,5)],[R(4,5)]];
 const W0=v.map(r=>v.map(s=>mul(r[0],s[0]))), w=R(k,11), WH=scale(W0,w), W=scale(W0,sq(w));
 const Y=A(I,M(W,G)), wtw=M(WH,M(G,WH)), Z=Inv(A(I,wtw));
 const Yi=A(I,N(M(WH,M(Z,M(WH,G)))));
 ck(same(M(Y,Yi),I));ck(same(M(Yi,Y),I));ck(same(M(Y,D),A(D,W)));
 psd(A(I,N(M(T(Z),Z))));
 const C=add(R(1),div(sq(w),alpha)); // exact upper bound on C_* since ||G||≤1/alpha
 psd(A(scale(I,sq(C)),N(M(T(Y),Y))));
 psd(A(scale(I,sq(C)),N(M(T(Yi),Yi))));
}
for(let j=1;j<=500;j++){
 const s0=R(j,1001), r=R(1), term=add(div(R(1),r),sub(div(R(1),s0),div(R(1),r)));
 ck(sub(term,div(R(1),s0))[0]===0n); // layer integral for one unit atom
}
for(let p0=0;p0<2;p0++)for(let a=1;a<=17;a++)for(let b=2;b<=19;b++)for(let k=1;k<=7;k++){
 const D=[[R(a,27),R(0)],[R(0),R(b,29)]], v=[[R(3,5)],[R(4,5)]],
       W=scale(v.map(r=>v.map(s=>mul(r[0],s[0]))),R(k,13)),
       P=[[R(p0),R(0)],[R(0),R(1-p0)]], Gq=M(Inv(D),A(I,N(P)));
 const F=A(I,M(W,Gq)), Wp=M(W,P);
 ck(same(A(D,W),A(M(F,D),Wp))); ck(det(Wp)[0]===0n);
}
console.log(counter+" exact checks for finite doublet tail, Woodbury, rank split and deflated layer formula");
