
// Positive and signed integer interval replay; row units 10^-29 and products 10^-58.
const Q=10n**10n;
const fl=(a,b)=>{if(b<0n){a=-a;b=-b;}return a>=0n?a/b:-((-a+b-1n)/b);};
const cl=(a,b)=>-fl(-a,b);
const mn=a=>a.reduce((a,b)=>a<b?a:b),mx=a=>a.reduce((a,b)=>a>b?a:b);
const add=(a,b)=>[a[0]+b[0],a[1]+b[1]],neg=a=>[-a[1],-a[0]],sub=(a,b)=>add(a,neg(b));
function mul(a,b){const v=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];return [fl(mn(v),Q),cl(mx(v),Q)];}
function rs(a,s,t=1){if(s<0)return rs(neg(a),-s,t);return [fl(a[0]*BigInt(s),BigInt(t)),cl(a[1]*BigInt(s),BigInt(t))];}
const A=[1715717460n,1415260820n,70565289000n,3288924750n,-14531196000n,-516818913n,-16086717900n,-354246893n];
const B=[-177230096000n,-5137847180n,128331713000n,6117076830n,-26029534700n,-945111434n,11784851400n,15264183800n];
const ae=A.map(_=>50000000n),be=[1120000000n,1120000000n,1700000000n,1700000000n,310000000n,310000000n,1700000000n,1700000000n];
const box=(m,e)=>m.map((v,j)=>[v-e[j],v+e[j]]);
const ts=r=>[rs(sub(r[4],r[2]),1,2),rs(sub(r[5],r[3]),1,2)];
const bs=(r,ref)=>ref?[rs(sub(r[2],r[6]),1,2),rs(sub(r[3],r[7]),1,2)]:[rs(sub(r[6],r[4]),1,2),rs(sub(r[7],r[5]),1,2)];
function combine(q,p){const a=box(A,ae),b=box(B,be),mix=(x,y)=>x.map((v,j)=>add(rs(v,p-q,p),rs(y[j],q,p)));let t=mix(ts(a),ts(b)),h=mix(bs(a,false),bs(b,true)),r=mix(a,b);const P=rs(sub(mul(h[0],t[1]),mul(h[1],t[0])),2),de=rs(add(mul(r[0],t[1]),mul(r[1],t[0])),-2);return {P,delta:de};}
for(const [q,p] of [[0,1],[1,1],[147,2000]])console.log(q,p,JSON.stringify(combine(q,p),(k,v)=>typeof v==='bigint'?String(v):v));
const aux=combine(147,2000);if(aux.P[1]>=0n||aux.delta[0]<=0n)throw Error("mixed signs did not close");
