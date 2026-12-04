import assert from 'node:assert/strict';
const abs=a=>a<0n?-a:a, g=(a,b)=>b?g(b,a%b):abs(a);
const Q=(a,b=1)=>{a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b;}const d=g(a,b);return [a/d,b/d];};
const add=([a,b],[c,d])=>Q(a*d+b*c,b*d),sub=([a,b],[c,d])=>Q(a*d-b*c,b*d);
const mul=([a,b],[c,d])=>Q(a*c,b*d),div=([a,b],[c,d])=>Q(a*d,b*c);
const z=Q(0),rng=n=>Array.from({length:n},(_,i)=>i),sum=a=>a.reduce(add,z);
const df=k=>rng(k).reduce((x,i)=>x*BigInt(2*i+1),1n);
const den=(d,k)=>rng(k).reduce((x,i)=>x*BigInt(d+2*i),1n);
const bin=(n,k)=>rng(k).reduce((x,i)=>x*BigInt(n-i)/BigInt(i+1),1n);
const fact=n=>rng(n).reduce((x,i)=>x*BigInt(i+1),1n);
const mom=(n,ee)=>ee.some(a=>a%2)?z:Q(ee.reduce((x,k)=>x*df(k/2),1n),den(n,ee.reduce((x,k)=>x+k,0)/2));
let checks=0;const eq=(a,b)=>{assert.deepStrictEqual(a,b);checks++;};const ok=a=>{assert(a);checks++;};
for(let a=0;a<=14;a++)for(let b=0;b<=14-a;b++)for(let c=0;c<=14-a-b;c++)for(let d=0;d<=14-a-b-c;d++){
 const angular=mom(3,[b,c,d]);let v=z;
 if((b+c+d)%2===0){
  const u=(b+c+d)/2;
  v=mul(angular,sum(rng(u+1).map(j=>mul(Q((j%2?-1n:1n)*bin(u,j)),mom(4,[a+2*j])))));
 }
 eq(v,mom(4,[a,b,c,d]));
}
for(let j=0;j<=22;j++)eq(div(mom(4,[2*j]),Q(fact(2*j))),Q(1n,4n**BigInt(j)*fact(j)*fact(j+1)));
const dot=(a,b)=>sum(a.map((x,i)=>mul(x,b[i]))),mat=(a,b)=>a.map(r=>rng(b[0].length).map(i=>dot(r,b.map(row=>row[i]))));
const rank=rows=>{
 const a=rows.map(r=>r.slice());let r=0;
 for(let j=0;j<a[0].length&&r<a.length;j++){
  const s=a.findIndex((v,i)=>i>=r&&v[j][0]!==0n);if(s<0)continue;
  [a[r],a[s]]=[a[s],a[r]];
  for(let i=r+1;i<a.length;i++){const x=div(a[i][j],a[r][j]);a[i]=a[i].map((v,l)=>sub(v,mul(x,a[r][l])));}
  r++;
 }
 return r;
};
for(const G of [rng(4).map(i=>rng(4).map(j=>Q(i===j?(i<2?1:-1):0))),rng(4).map(i=>rng(4).map(j=>Q((i+2)%4===j?1:0)))]){
 for(let s=-1;s<=1;s+=2){
  const P=G.map((r,i)=>r.map((v,j)=>div(add(Q(i===j?1:0),mul(Q(s),v)),Q(2))));
  eq(mat(P,P),P);eq(rank(P),2);
  for(let i=1;i<=12;i++){
   const C=rng(3).map(j=>rng(3).map(k=>Q((j+1)*(k+2)+(i%5)*(j===k?1:0))));
   const D=rng(12).map(j=>rng(12).map(k=>mul(P[Math.floor(j/3)][Math.floor(k/3)],C[j%3][k%3])));
   ok(rank(D)<=6);
  }
 }
}
console.log(checks+" exact quaternion cubature and hopping-rank checks");
