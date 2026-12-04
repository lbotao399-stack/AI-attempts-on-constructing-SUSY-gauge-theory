const Q=(a,b=1n)=>[BigInt(a),BigInt(b)], add=([a,b],[c,d])=>Q(a*d+b*c,b*d),neg=([a,b])=>Q(-a,b),sub=(a,b)=>add(a,neg(b)),mul=([a,b],[c,d])=>Q(a*c,b*d),s=a=>mul(a,a), le=([a,b],[c,d])=>a*d<=b*c;
const ls=[...Array.from({length:25},(_,i)=>{const a=BigInt(i),b=25n;return [Q(2n*a*b,b*b+a*a),Q(b*b-a*a,b*b+a*a)]}),[Q(1),Q(0)]];
let n=0;
for(let i=0;i<ls.length;i++)for(const [y,yc] of ls){
 const [e,ec]=ls[i],u=s(e),v=s(y), low=le(add(u,v),Q(1)),f=low?s(add(mul(e,yc),mul(ec,y))):Q(1);
 for(let z=0;z<=i;z++){const [a,ac]=ls[z];for(const d of [Q(1),Q(-1)]){
  const p=s(add(mul(a,yc),mul(d,mul(ac,y))));
  if(!le(p,f))throw Error("effect probability angular bound");
  n++;
 }}
 if(low && (!le(f,s(add(mul(e,yc),mul(ec,y))))||!le(s(add(mul(e,yc),mul(ec,y))),f)))throw Error("sharp example");
}
console.log(n+" exact rational angular projection comparisons");
