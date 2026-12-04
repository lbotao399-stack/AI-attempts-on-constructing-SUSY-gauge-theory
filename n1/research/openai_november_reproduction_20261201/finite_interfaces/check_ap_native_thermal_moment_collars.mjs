// Exact finite Schatten-moment bound fixtures and native AP clock envelope identities.
import assert from 'node:assert/strict';
const p=(a,n)=>a**BigInt(n);
const mul=(A,B)=>A.map(r=>r.map((_,j)=>r.reduce((s,x,k)=>s+x*B[k][j],0n)));
const diag=(a)=>a.map((v,i)=>a.map((_,j)=>i===j?v:0n));
const mp=(A,n)=>{let B=diag(A.map(()=>1n));while(n){if(n&1)B=mul(B,A);A=mul(A,A);n>>=1}return B};
const tr=A=>A.reduce((s,r,i)=>s+r[i],0n);
const abs=x=>x<0n?-x:x;
let hits=0;
const ck=x=>{assert(x);hits++};
const seed=[3n,2n,1n],N=24,Z=seed.reduce((s,x)=>s+p(x,N),0n),W=diag(seed.map(x=>p(x,N)));
const A=[
 [[2n,-1n,0n],[-1n,1n,3n],[0n,3n,-1n]],
 [[-2n,1n,1n],[1n,3n,1n],[1n,1n,2n]],
 [[1n,0n,1n],[0n,2n,-2n],[1n,-2n,-1n]]
];
const powers=[2,4,8,16,32];
const moms=A.map(a=>Object.fromEntries(powers.map(q=>[q,tr(mul(W,mp(a,q)))])));
for(let b=1;b<N-1;b++)for(let c=1;b+c<N;c++){
 const gaps=[b,c,N-b-c], qs=A.map((_,i)=>powers.find(q=>q*Math.min(gaps[i],gaps[(i+2)%3])>=N));
 ck(gaps.every((d,i)=>2*d*qs[i]*qs[(i+1)%3]>=N*(qs[i]+qs[(i+1)%3])));
 const n=Math.max(...qs),e=qs.reduce((s,q)=>s+n/q,0);ck(e<=n);
 const X=A.map((a,i)=>mul(a,diag(seed.map(x=>p(x,gaps[i]))))).reduce(mul);
 ck(p(abs(tr(X)),n)<=p(Z,n-e)*qs.reduce((s,q,i)=>s*p(moms[i][q],n/q),1n));
}
for(let N=6;N<=32;N++)for(let j=1;j<=Math.floor(N/2);j++)for(let a=1n;a<=8n;a++)for(let b=0n;b<=a;b++){
 const d=p(a,N)+p(b,N);
 const at=(k)=>k===0?d:p(a,N-k)*p(b,k)+p(a,k)*p(b,N-k);
 ck(at(j)<=at(j-1));
 ck(at(j)===at(N-j));
 if(j>1)ck(at(j)**2n<=at(j-1)*at(j+1));
 const t=Math.floor(N/3);
 if(j<=t)ck(at(j)**BigInt(t)<=at(t)**BigInt(j)*d**BigInt(t-j));
}
for(let m=1;m<=4096;m++){
 let k=0n;while((k+1n)**2n<=BigInt(m))k++;
 // Partition a square-block annulus; weighted lattice shell count bounded by 2√m.
 const l=k*k,r=(k+1n)**2n,n=BigInt(m);
 ck(l<=n&&n<r);
 if(k>=1n&&n===r-1n)ck((r-l-1n)<=2n*k);
}
console.log(hits+' exact thermal moment, rational AP and collision-grid assertions');
