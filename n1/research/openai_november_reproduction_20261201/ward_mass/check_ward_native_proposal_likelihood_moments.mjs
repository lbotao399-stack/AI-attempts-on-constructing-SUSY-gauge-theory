import assert from 'node:assert/strict';
let checks=0;
const ck=(x)=>{assert(x);checks++};
for(let N=4;N<=50;N++){
 const n=Math.floor(N/2),pos=new Set(Array.from({length:n},(_,i)=>2*i));
 for(const y of pos){ck(!pos.has((y+1)%N));ck(!pos.has((y-1+N)%N));}
 for(const t of pos){if(t>0)ck(!pos.has(t-1)); if(t+1<N)ck(!pos.has(t+1));}
 const ids=new Set();
 for(let x=0;x<N;x++)for(let z=0;z<N;z++)for(const t of pos)for(const y of pos){
   const k=x+N*(y+N*(z+N*t)); ids.add(k);
 }
 ck(ids.size===N*N*n*n); if(N===36)ck(ids.size===419904);
}
// e < 11/4: first four terms sum 8/3; remaining tail <= (1/24)/(1-1/5) = 5/96.
ck(261n<264n);
ck(11n**7n<36n**2n*4n**7n);
// At x=28, 1-3/(8x)-15/(32x²)= (32x²−12x−15)/(32x²).
const x=28n, D=32n*x*x, L=D-12n*x-15n;
for(const [p,q,a,b] of [[2n,3n,14n,25n],[1n,2n,9n,25n]])
 ck(p**3n*D*D*b*b<q**3n*L*L*a*a);
for(let a=1n;a<=100n;a++)for(let b=0n;b<=a;b++){
 // v=b/a: check square floor difference after clearing denominators.
 const s=2n*a*a-a*b-b*b;
 ck(s>=0n);ck(s*s<=4n*a**3n*(a-b));
}
// Exact finite exterior law fixture: p are proposal weights; r/span are native likelihoods.
const P=[[3n,2n,1n],[4n,7n]], R=[[2n,1n,4n],[3n,5n]], C=[[-1n,5n,-8n],[6n,-4n]];
const sum=a=>a.reduce((x,y)=>x+y,0n);
const ext=P.map(sum), den=ext[0]*ext[1],norm=sum(ext);
const raw=P.map((p,i)=>sum(p.map((v,j)=>v*R[i][j]*C[i][j])));
const sq=P.map((p,i)=>sum(p.map((v,j)=>v*(R[i][j]*C[i][j])**2n)));
const collapseDen=P.map((p,i)=>sum(p.map((v,j)=>v*R[i][j])));
ck(raw[0]===-28n&&raw[1]===-68n);
ck(sum(raw)===-96n);
const secondRB=sum(raw.map((r,i)=>r*r*(den/ext[i])));
ck(secondRB<den*sum(sq));
// Nested physical mean times proposal-conditional ratio equals full likelihood times mark.
// Target pair means −28/12 and −68/47, times likelihood ratios 12/6 and 47/11.
const targetNum=[-7n,-68n], targetDen=[3n,47n];
for(let i=0;i<2;i++)ck(collapseDen[i]>0n&&targetNum[i]*collapseDen[i]===raw[i]*targetDen[i]);
const i=0;
const separatelyProposalMean=sum(P[i].map((p,j)=>p*C[i][j]));
ck(collapseDen[i]*separatelyProposalMean!==ext[i]*raw[i]);
console.log(checks+" exact grid, radial-envelope and weighted-projection checks");
