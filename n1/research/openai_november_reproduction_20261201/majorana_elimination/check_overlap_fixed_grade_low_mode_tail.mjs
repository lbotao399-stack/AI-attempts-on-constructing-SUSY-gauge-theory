// Exact rational squared-weight tests for overlap source and partition comparison.
const gcd=(a,b)=>{a=a<0n?-a:a;while(b)[a,b]=[b,a%b];return a;};
function q(a,b=1n){a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b;}if(!b)throw Error("zero reference");const g=gcd(a,b);return[a/g,b/g];}
const plus=(a,b)=>q(a[0]*b[1]+a[1]*b[0],a[1]*b[1]);
const neg=a=>[-a[0],a[1]], sub=(a,b)=>plus(a,neg(b)), mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]), div=(a,b)=>q(a[0]*b[1],a[1]*b[0]);
const cmp=(a,b)=>a[0]*b[1]-a[1]*b[0];
const sq=a=>mul(a,a), one=q(1),zero=q(0),pow=(a,k)=>{let z=one;for(let t=0;t<k;t++)z=mul(z,a);return z;};
const prod=a=>a.reduce(mul,one),sum=a=>a.reduce(plus,zero);
const mass=(r,s)=>plus(r,mul(sub(one,r),sq(s)));let seed=3,checks=0;
const rnd=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%17;};
const ck=(x,msg)=>{if(!x)throw Error(msg);checks++;};
for(let i=0;i<355;i++){
 const L=1+i%13, b=q(1+rnd(),17),m=mul(b,q(rnd(),16)), t=q(rnd(),16),tt=sq(t), d=sub(sq(b),sq(m));
 const r=Array.from({length:L},(_,j)=>j===0&&i%3===0?zero:q(rnd(),16)).sort((a,c)=>Math.sign(Number(cmp(a,c))));
 const x=r.map(u=>mass(u,m)),y=r.map(u=>mass(u,b)),rho=x.map((u,j)=>div(u,y[j]));
 const cnt=r.filter(u=>cmp(u,tt)<=0n).length,h=L-cnt;
 const z=div(mass(tt,m),mass(tt,b));
 for(let k=0;k<=L;k++){
  ck(cmp(prod(rho.slice(k)),pow(z,Math.max(0,cnt-k)))<=0n,"source ratio");
 }
 const a=prod(rho.slice(0,cnt)), exact=prod(rho);
 if(h===0){ck(!cmp(a,exact),"empty high product");continue}
 const T=sum(r.slice(cnt).map((v,j)=>div(sub(one,v),x[cnt+j]))), B=sum(r.slice(cnt).map((v,j)=>div(sub(one,v),y[cnt+j])));
 const lower=div(a,pow(plus(one,div(mul(d,T),q(h))),h));
 const upper=div(a,plus(one,mul(d,T)));
 ck(cmp(lower,exact)<=0n,"weighted AMGM lower");
 ck(cmp(exact,upper)<=0n,"first product upper");
 const U=sub(one,mul(d,B)),bon=cmp(U,zero)>0n?U:zero;
 ck(cmp(mul(a,bon),exact)<=0n,"Bonferroni lower");
}
console.log({exactChecks:checks,fixtures:355});
