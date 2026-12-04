// Exact algebra checks; analytic forced-box tails come from the donor theorem.
import { strict as assert } from 'node:assert';
const abs=x=>x<0n?-x:x;
const pf=A=>{
 let n=A.length;if(!n)return 1n;
 let p=0n;
 for(let j=1;j<n;j++){
  let r=Array.from({length:n},(_,i)=>i).filter(i=>i!==0&&i!==j);
  p+=(j%2?1n:-1n)*A[0][j]*pf(r.map(i=>r.map(k=>A[i][k])));
 }return p;
};
let tests=0;
for(let seed=0;seed<180;seed++){
 const n=8, A=Array.from({length:n},()=>Array(n).fill(0n));
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++) A[j][i]=-(A[i][j]=BigInt(((31*i+61*j+27*i*j+seed*(1+i+j))%101)-50));
 const diag=[BigInt(seed-80),BigInt(seed+34),BigInt(seed*2-45),BigInt(seed*3+8)];
 // First two canonical pairs are angular removal, last two additional marked masses.
 const B=A.map(x=>x.slice());
 for(let k=0;k<4;k++) { B[2*k][2*k+1]+=diag[k]; B[2*k+1][2*k]-=diag[k]; }
 let all=0n, noRemoval=0n;
 for(let s=0;s<16;s++){
  let d=1n,r=[];
  for(let k=0;k<4;k++) if(s>>k&1){d*=diag[k];}else{r.push(2*k,2*k+1);}
  const t=d*pf(r.map(i=>r.map(j=>A[i][j])));
  all+=t;if(!(s&3))noRemoval+=t;
 }
 assert.equal(all,pf(B));tests++;
 const C=B.map(x=>x.slice());
 for(let k=0;k<2;k++) { C[2*k][2*k+1]-=diag[k]; C[2*k+1][2*k]+=diag[k]; }
 assert.equal(noRemoval,pf(C));tests++;
}
// From product flag bounds P(S included) <= eta^|S|, expand exactly product
// (1+w I_i), and compare numerator to the all-subsets product bound.
for(let n=1;n<=8;n++){
 const power=(a,b)=>a**BigInt(b), a=3n,b=97n;
 const distribution=Array.from({length:1<<n},(_,s)=>{
   let k=0;for(let i=0;i<n;i++)k+=(s>>i)&1;
   return power(a,k)*power(b-a,n-k);
 });
 for(let w=0n;w<20n;w++){
  let defect=0n;
  for(let s=0;s<1<<n;s++){
   let k=0;for(let i=0;i<n;i++)k+=(s>>i)&1;
   defect+=distribution[s]*(power(1n+w,k)-1n);
  }
  assert.equal(defect,power(b+w*a,n)-power(b,n));tests++;
 }
}
console.log(tests+' exact checks');