import assert from 'node:assert/strict';
let checks=0;
const ok=x=>{assert(x);checks++};
const eq=(a,b)=>ok(a===b);
const all=[0,1,2],shell=[0,1];
const sum=a=>a.reduce((z,b)=>z+b,0n);
for(let seed=0;seed<1024;seed++){
 const tables=shell.map(s=>all.map(x=>all.map(z=>BigInt(((seed+1)*(x+1)+3*(z+1)*(s+1)+7*x*z+seed*z*z+11*s*x)%17))));
 const T=tables.map(a=>sum(a.flat())); if(T.some(t=>!t))continue;
 const F=[1n,3n,BigInt(2+seed%5)], W=shell.map(s=>all.map(z=>BigInt(1+(s+1)*(z+1)+(seed%9)*z)));
 let A=0n,B=0n,GA=0n,GB=0n,ma=0n,mb=1n,Ma=1n,Mb=0n,maRatio=0n,MbMin=0n;
 for(const s of shell){
  const tab=tables[s],scale=BigInt(s+2)*T[1-s]**2n; // common denominator T[0]^2*T[1]^2 times common shell factor
  const A0=sum(all.flatMap(x=>all.map(z=>F[x]*W[s][z]*tab[x][z])));
  const EF=sum(all.map(x=>F[x]*sum(tab[x])));
  const EW=sum(all.map(z=>W[s][z]*sum(all.map(x=>tab[x][z]))));
  ma+=scale*T[s]*A0; Ma += scale*EF*EW;
  for(const x of all)for(const z of all)for(const xp of all)for(const zp of all){
   const t=scale*F[x]*W[s][z],a=tab[x][z]*tab[xp][zp],b=tab[x][zp]*tab[xp][z];
   A+=t*a;B+=t*b;
   if(a>0n&&b>0n&&(seed+x+xp+z+zp+s)%9!==0){
    GA+=t*a;GB+=t*b;
    if(a*mb>maRatio* b){maRatio=a;mb=b;}
    if(a*Mb<MbMin*b || Mb===0n){MbMin=a;Mb=b;}
   }
  }
 }
 eq(A,ma);eq(B,Ma-1n);
 // Equivalent multiplied tilted bounds, computed with cross-ratio max/min on good set.
 if(GA&&GB){ok(GA*mb<=maRatio*GB);ok(GA*Mb>=MbMin*GB);ok(A*Mb>=MbMin*GB);ok(GA*mb<=maRatio*B);}
}
for(let seed=1;seed<=256;seed++){
 // Two correlated shells, each tilted inner bit depends solely on its own shell.
 // E[f|E]E[g|E] and E[f|S]E[g|T] then coincide, but factorized shell replicas do not.
 const d=BigInt(seed), a=[1n,1n+d], b=[2n,2n+2n*d], law=[1n,0n,0n,3n];
 const F=law[0]*a[0]+law[3]*a[1],G=law[0]*b[0]+law[3]*b[1];
 const joint=law[0]*a[0]*b[0]+law[3]*a[1]*b[1];
 eq(4n*joint-F*G,6n*d*d);
 ok(4n*joint>F*G);
}
console.log(checks+" exact shell reduction checks");
