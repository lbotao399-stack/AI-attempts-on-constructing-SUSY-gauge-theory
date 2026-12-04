import assert from 'node:assert/strict';
let checks=0;const ok=v=>{assert(v);checks++;};
const sum=a=>a.reduce((s,v)=>s+v,0n);
const dot=(a,b)=>sum(a.map((v,j)=>v*b[j]));
const tr=(a,n)=>a.map((_,i)=>a[((i-n)%a.length+a.length)%a.length]);
const dif=a=>a.map((v,i)=>v-tr(a,1)[i]);
const W=(a,L,sgn)=>a.map((_,i)=>sum(Array.from({length:L},(_,s)=>tr(a,sgn*s)[i])));
const abs=x=>x<0n?-x:x;
function choose(n,k){let x=1n;for(let j=1;j<=k;j++)x=x*BigInt(n+1-j)/BigInt(j);return x;}
for(let N=5;N<=16;N++)for(let L=1;L<=5;L++)for(let r=1;r<=4;r++)for(let k=1;k<=4;k++){
 const Q=a=>{for(let j=0;j<r;j++)a=W(W(a,L,1),L,-1);return a;};
 const den=BigInt(L)**BigInt(2*r), full=den**BigInt(k);
 const delta=Array.from({length:N},(_,i)=>i===0?1n:0n);
 let thin=delta;for(let j=0;j<r;j++)thin=dif(thin);
 let gap=thin, c1=Array(N).fill(0n), term=thin;
 for(let j=1;j<=k;j++){
   gap=Q(gap).map((n,i)=>den*gap[i]-n);
   term=Q(term);
   c1=c1.map((v,i)=>v+BigInt((-1)**(j+1))*choose(k,j)*den**BigInt(k-j)*term[i]);
 }
 const c=thin.map((n,i)=>full*n-gap[i]);
 for(let i=0;i<N;i++)ok(c[i]===c1[i]);
 ok(sum(c.map(abs))*BigInt(L)**BigInt(r)<=full*(2n**BigInt(k)-1n)*2n**BigInt(r));
 const loss=full*full*dot(thin,thin)-dot(c,c);
 ok(loss>=0n);
 let thinHi=thin;for(let j=0;j<k;j++)thinHi=dif(thinHi);
 ok(12n**BigInt(k)*loss<=2n*BigInt(r*(L*L-1))**BigInt(k)*full**2n*dot(thinHi,thinHi));
}
console.log(checks+' exact higher-order filter identities');
