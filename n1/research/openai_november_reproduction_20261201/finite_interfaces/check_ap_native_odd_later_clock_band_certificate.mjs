// Exact rational replay for separated native AP low-band/annulus filters.
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
const Q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);const g=gcd(a,b);return b<0n?[-a/g,-b/g]:[a/g,b/g];};
const add=(a,b)=>Q(a[0]*b[1]+a[1]*b[0],a[1]*b[1]);
const neg=a=>[-a[0],a[1]], sub=(a,b)=>add(a,neg(b)), mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]), div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]);
const abs=a=>a[0]<0n?neg(a):a, cmp=(a,b)=>sub(a,b)[0], one=Q(1),zero=Q(0),half=Q(1,2), sum=x=>x.reduce(add,zero);
const pow=(a,k)=>k>=0?Q(a[0]**BigInt(k),a[1]**BigInt(k)):pow([a[1],a[0]],-k);
const c=(a,v)=>mul(half,add(pow(v,a),pow(v,-a))); // v=exp(gap/2), a=twice clock distance
const det=([a,b,c])=>add(sub(mul(a[0],sub(mul(b[1],c[2]),mul(b[2],c[1]))),mul(a[1],sub(mul(b[0],c[2]),mul(b[2],c[0])))),mul(a[2],sub(mul(b[0],c[1]),mul(b[1],c[0]))));
let checks=0;const ck=(z)=>{if(!z)throw Error('certificate fails');checks++;};
for(const n of [36,39,48,57,72,99,120]){
 const j=n/3,r=Math.max(1,Math.floor(n/24)),a=n-2*j, b=a-2*r,e=a-4*r;
 ck(e>=0&&a>b&&b>e&&j>0&&j+2*r<n);
 const u=[e,b,a], vals=v=>u.map(x=>c(x,v));
 for(const lo of [one,Q(101,100),Q(102,100)])for(const hi of [Q(103,100),Q(106,100),Q(111,100)]){
 const L=vals(lo),H=vals(hi), cf=[sub(mul(L[1],H[2]),mul(L[2],H[1])),sub(mul(L[2],H[0]),mul(L[0],H[2])),sub(mul(L[0],H[1]),mul(L[1],H[0]))].map(neg);
 const s=sum(cf.map(abs));ck(s[0]>0n);
 const k=div(H[1],H[2]); ck(cmp(k,one)<0n&&cmp(k,zero)>0n);
 const clocks=[0,1,2].map(x=>x*2*r);
 for(const v of Array.from({length:17},(_,i)=>Q(100+i,100))){
 const f=vals(v), D=det([L,H,f]), p=sum(cf.map((x,i)=>mul(x,f[i])));
 ck(!cmp(p,neg(D)));
 const ann=div(p,mul(s,f[2])), low=div(sub(div(f[1],f[2]),k),sub(one,k));
 ck(cmp(ann,one)<=0n);
 if(cmp(v,lo)<0||cmp(v,hi)>0)ck(cmp(ann,zero)<0n);
 else if(!cmp(v,lo)||!cmp(v,hi))ck(!cmp(ann,zero));
 else ck(cmp(ann,zero)>0n);
 ck(cmp(low,cmp(v,hi)<=0?one:zero)<=0);
 // Independent original two AP orientations, transfer eigenvalues 1 and v^-2.
 const g0=add(pow(v,-2*j),pow(v,-2*(n-j)));
 for(let jx=0;jx<3;jx++){const t=j+clocks[jx]/2;
 const gp=add(pow(v,-2*t),pow(v,-2*(n-t)));
 ck(!cmp(div(gp,g0),div(f[2-jx],f[2])));
 }
 }
 }
}
console.log({exact_checks:checks});
