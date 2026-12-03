// Exact disordered time-transfer replay on the AP seam.
import assert from 'node:assert/strict';
const p=1009;
const mod=x=>((x%p)+p)%p;
const pow=(x,e)=>{let y=1;for(;e;e>>=1,x=mod(x*x))if(e&1)y=mod(y*x);return y;};
function inverse(a){
 const n=a.length, b=a.map((r,i)=>[...r.map(mod),...Array.from({length:n},(_,j)=>Number(j===i))]);
 for(let j=0;j<n;j++){
  const k=b.findIndex((r,i)=>i>=j&&r[j]!==0); if(k<0)return null;
  [b[k],b[j]]=[b[j],b[k]];
  const inv=pow(b[j][j],p-2);b[j]=b[j].map(x=>mod(inv*x));
  for(let i=0;i<n;i++)if(i!==j){const q=b[i][j];b[i]=b[i].map((x,h)=>mod(x-q*b[j][h]));}
 }
 return b.map(r=>r.slice(n));
}
const mat=(n,m,f)=>Array.from({length:n},(_,i)=>Array.from({length:m},(_,j)=>mod(f(i,j))));
const mul=(a,b)=>mat(a.length,b[0].length,(i,j)=>a[i].reduce((s,aik,k)=>s+aik*b[k][j],0));
const add=(a,b)=>mat(a.length,a[0].length,(i,j)=>a[i][j]+b[i][j]);
const eye=n=>mat(n,n,(i,j)=>Number(i===j));
const mv=(a,x)=>mul(a,x.map(z=>[z])).map(z=>z[0]);
const plus=(a,b)=>a.map((x,i)=>mod(x+b[i]));
let checked=0;
for(let seed=1;seed<=160;seed++){
 let rnd=seed;const draw=()=>{rnd=(1664525*rnd+1013904223)>>>0;return (rnd>>>8)%p;};
 const N=3+seed%7, D=mat(4*N,4*N,()=>0), f=Array.from({length:4*N},draw);
 const H=seed%3===0?eye(2):seed%3===1?[[0,1],[1,0]]:[[1,0],[0,p-1]], Hi=inverse(H);
 const HH=mat(4,4,(i,j)=>(i>>1)===(j>>1)?H[i%2][j%2]:0);
 const T=[], sources=[], aux=[];
 for(let t=0;t<N;t++){
  const a=draw(),b=draw(),c=draw(),A=[[a,b],[b,c]],Ai=inverse(A);
  if(!Ai)break;
  const V=mat(2,2,draw), Vm=mat(2,2,(i,j)=>-V[j][i]);
  for(let i=0;i<4;i++)for(let j=0;j<4;j++)D[4*t+i][4*t+j]=i<2?(j<2?A[i][j]:Vm[i][j-2]):(j<2?V[i-2][j]:A[i-2][j-2]);
  for(let i=0;i<2;i++){
    for(let j=0;j<2;j++) {
     D[4*t+i][4*((t+1)%N)+j]=t===N-1?H[i][j]:-Number(i===j);
     D[4*t+i+2][4*((t+N-1)%N)+j+2]=t===0?Hi[i][j]:-Number(i===j);
    }
  }
  const E=mul(Ai,V),J=mul(Vm,Ai),C=mul(Vm,E),fm=f.slice(4*t,4*t+2),fp=f.slice(4*t+2,4*t+4);
  T.push(mat(4,4,(i,j)=>i<2?(j<2?A[i][j]-C[i][j]:J[i][j-2]):(j<2?-E[i-2][j]:Ai[i-2][j-2])));
  sources.push([...plus(fm.map(x=>-x),mv(J,fp)),...mv(Ai,fp)]);aux.push([E,Ai,fp]);
 }
 if(T.length!==N)continue;
 const Di=inverse(D);let M=eye(4),r=[0,0,0,0];
 for(let t=0;t<N;t++){M=mul(T[t],M);r=plus(mv(T[t],r),sources[t]);}
 const Mi=inverse(add(M,HH));
 assert.equal(Boolean(Di),Boolean(Mi));
 if(!Mi)continue;
 let z=mv(Mi,r.map(x=>-x));const via=[];
 for(let t=0;t<N;t++){
  const [E,Ai,fp]=aux[t],m=z.slice(0,2),p0=z.slice(2);
  via.push(...m,...plus(mv(E,m).map(x=>-x),mv(Ai,plus(p0,fp))));z=plus(mv(T[t],z),sources[t]);
 }
 assert.deepEqual(via,mv(Di,f));checked++;
}
console.log(checked+' exact disordered AP current-source replays');
