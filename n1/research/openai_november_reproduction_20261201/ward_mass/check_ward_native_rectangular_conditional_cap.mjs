// Rational replay of the native Nt=38 hard-complement certificate.
const g=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a};
const Q=(a,b=1)=>{a=BigInt(a);b=BigInt(b);let f=g(a,b);if(b<0n)f=-f;return [a/f,b/f]};
const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>Q(-a[0],a[1]),sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]),pow=(a,b)=>Q(a[0]**BigInt(b),a[1]**BigInt(b)),lt=(a,b)=>a[0]*b[1]<a[1]*b[0];
const ck=(v,n)=>{if(!v)throw Error(n)};
const S=Q(40,401), C=Q(399,401), x=Q(249,250), v=Q(179,1000), one=Q(1), half=Q(1,2);
ck(add(pow(S,2),pow(C,2))[0]===1n,"unit original");
ck(lt(mul(Q(4),sub(one,pow(x,2))),pow(v,2)),"cap link Wilson perturbation");
const gap=sub(half,mul(Q(2),S)), rel=div(v,gap);
ck(lt(rel,Q(3,5)),"oriented Pfaffian floor");
const k=div(mul(Q(2),add(pow(half,13),pow(half,25))),sub(one,pow(half,38)));
const err=mul(mul(div(pow(S,2),Q(36**3)),pow(k,2)),div(v,sub(one,rel)));
ck(lt(err,Q(57,10n**16n)),"reader interval");
const H=Q(2,25), sinlb=sub(one,div(pow(H,2),Q(6)));
ck(lt(H,Q(1,10)),"small angle");
const uppercos=add(sub(one,div(pow(H,2),Q(2))),div(pow(H,4),Q(24)));
ck(lt(x,uppercos)&&lt(x,sub(one,div(pow(H,2),Q(2)))),"integrated subcap");
const capmin=div(mul(Q(7,11),mul(pow(sinlb,2),pow(H,3))),Q(3)); // 2/pi > 7/11
ck(lt(Q(1,10000),capmin),"Haar mass");
const exponent=mul(Q(15),add(mul(Q(6),sub(one,x)),mul(S,v)));
ck(lt(exponent,Q(2,3)),"Wilson normalizer floor via log 2 > 2/3");
const bP=Q(13213,10n**17n), bM=Q(22539,10n**17n); // outward strict lower abs BB at the exact hole
const floor=mul(mul(pow(Q(2,5),6),Q(93,100)),Q(1,20000));
for(const b of [bP,bM])ck(lt(Q(1,10n**20n),mul(sub(b,err),floor)),"signed Haar integral margin");
console.log({err:Number(err[0])/Number(err[1]),haarFloor:Number(capmin[0])/Number(capmin[1]),exponent:Number(exponent[0])/Number(exponent[1]),signedMargin:[bP,bM].map(b=>{const z=mul(sub(b,err),floor);return Number(z[0])/Number(z[1]);})});
