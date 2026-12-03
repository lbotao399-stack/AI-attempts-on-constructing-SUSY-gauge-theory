
const Q=10n**10n;
const fl=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b), cl=(a,b)=>-fl(-a,b);
const add=(a,b)=>[a[0]+b[0],a[1]+b[1]],neg=a=>[-a[1],-a[0]],sub=(a,b)=>add(a,neg(b));
const mu=(a,b)=>{const v=[a[0]*b[0],a[1]*b[0],a[0]*b[1],a[1]*b[1]];return [fl(v.reduce((a,b)=>a<b?a:b),Q),cl(v.reduce((a,b)=>a>b?a:b),Q)];};
const hf=a=>[fl(a[0],2n),cl(a[1],2n)],tw=a=>[2n*a[0],2n*a[1]];
const c=[-160519188000n,-4360141400n,133454703000n,6356143690n,-26846334300n,-972174183n,17472246600n,15457983900n,-29025682800n,-752994905n];
const e=[780000000n,780000000n,670000000n,670000000n,470000000n,470000000n,1070000000n,1070000000n,610000000n,610000000n];
const r=c.map((a,i)=>[a-e[i],a+e[i]]);
const t=[hf(sub(r[4],r[2])),hf(sub(r[5],r[3]))];
const b=[hf(sub(sub(r[8],r[4]),sub(r[6],r[2]))),hf(sub(sub(r[9],r[5]),sub(r[7],r[3])))];
const P=tw(sub(mu(b[0],t[1]),mu(b[1],t[0]))),delta=neg(tw(add(mu(r[0],t[1]),mu(r[1],t[0]))));
console.log("P and delta dyadic-style decimal integer outputs, scale 10^10 in 10^-58 units",P.map(String),delta.map(String));
if(P[1]>=0n||delta[1]>=0n)throw Error("expected both strict negative");
