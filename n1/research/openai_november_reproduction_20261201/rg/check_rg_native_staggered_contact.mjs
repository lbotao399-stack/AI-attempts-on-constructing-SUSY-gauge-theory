// Exact algebraic tests of complementary transports, the envelope identity and seam parity.
import assert from 'node:assert/strict';
let count=0;
const ck=(x)=>{assert(x); ++count};
const prod=(A,B)=>A.map(r=>r.map((_,j)=>r.reduce((s,x,k)=>s+x*B[k][j],0n)));
const det=A=>{
 if(!A.length)return 1n;
 return A[0].reduce((s,x,j)=>s+BigInt(j%2?-1:1)*x*det(A.slice(1).map(r=>r.filter((_,k)=>k!==j))),0n);
};
const adj=A=>A.map((r,i)=>r.map((_,j)=>BigInt((i+j)%2?-1:1)*det(A.filter((_,k)=>k!==j).map(r=>r.filter((_,k)=>k!==i)))));
for(let n=3;n<=6;n++)for(let edge=0;edge<1<<n;edge++){
 const row=Array.from({length:n},(_,x)=>x);
 const H=row.map(x=>row.map(y=>x===y?5n:0n));
 for(let x=0;x<n;x++){const y=(x+1)%n;H[x][y]=H[y][x]=edge>>x&1?-1n:1n;}
 const T=H.map((r,i)=>r.map((v,j)=>(i===j?10n:0n)-v)),d=det(H),e=det(T),G=adj(H),J=adj(T),GJ=prod(G,J);
 ck(d>0n&&e>0n);
 for(let i=0;i<n;i++)for(let j=0;j<n;j++){
  ck(10n*GJ[i][j]===d*J[i][j]+e*G[i][j]);
  if(n%2===0)ck(T[i][j]===BigInt((i+j)%2?-1:1)*H[i][j]);
 }
 const K=J.map((r,i)=>r.map((v,j)=>v*G[j][i]));
 for(let fcase=0;fcase<8;fcase++){
  const f=row.map(i=>BigInt((fcase*i*i+3*i+fcase)%11-5));
  let tr=0n,right=0n,rem=0n;
  for(let i=0;i<n;i++)for(let j=0;j<n;j++){
   tr+=f[i]*f[j]*K[i][j];right+=f[i]**2n*K[i][j];rem+=(f[i]-f[j])**2n*K[i][j];
  }
  ck(2n*tr===2n*right-rem);ck(tr>=0n);
 }
}
for(let n=3;n<=8;n++){
 const points=Array.from({length:n*n*n},(_,i)=>[i%n,Math.floor(i/n)%n,Math.floor(i/n/n)]);
 const I=(x,y,z)=>((x+n)%n)+n*((y+n)%n)+n*n*((z+n)%n);
 const f=points.map(([x,y,z])=>BigInt((x*x+3*y*y+5*z*z+7*x*y*z)%17-8));
 const eng=points.reduce((s,p,i)=>s+p.reduce((u,_,j)=>{const q=p.slice();q[j]++;return u+(f[I(...q)]-f[i])**2n},0n),0n);
 for(const v of points){
  const d=v.reduce((a,k)=>a+Math.min(k,n-k),0);
  const dif=points.reduce((s,p,i)=>s+(f[I(...p.map((x,j)=>x+v[j]))]-f[i])**2n,0n);
  ck(dif<=BigInt(d*d)*eng);
 }
}
console.log(count+' exact complementary spectrum, envelope, and periodic shift identities');
