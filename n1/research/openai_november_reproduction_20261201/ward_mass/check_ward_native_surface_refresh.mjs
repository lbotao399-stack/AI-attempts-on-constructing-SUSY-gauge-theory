import assert from 'node:assert/strict';
let checks=0;
const ck=x=>{assert(x);checks++};
for(let N=3;N<=12;N++) {
 const V=N**4,M=4*V,face=[];
 const at=(a,mu)=>4*a.reduce((v,x,k)=>v+x*N**k,0)+mu;
 const step=(a,j)=>a.map((x,k)=>k===j?(x+1)%N:x);
 let order=[0,1,2,3]; if(N%2)order.reverse();
 const idx=(a,mu)=>4*Math.floor(at(a,mu)/4)+order[mu];
 for(let j=0;j<V;j++){
  const a=Array.from({length:4},(_,k)=>Math.floor(j/N**k)%N);
  for(let mu=0;mu<4;mu++)for(let nu=mu+1;nu<4;nu++)
   face.push([idx(a,mu),idx(step(a,mu),nu),idx(step(a,nu),mu),idx(a,nu)]);
 }
 const curve=Array(M+1).fill(0),local=Array(M).fill(0);
 for(const f of face){curve[Math.min(...f)+1]++;curve[Math.max(...f)+1]--;for(const u of f)local[u]++;}
 let b=0;
 for(let i=0;i<=M;i++){b+=curve[i];ck(0<=b&&b<=12*N**3);if(i<M)ck(local[i]===6);}
 ck(b===0);
}
// Exact witnessed cancellation for every pair of toy +/- link lists and every prefix
// including nonuniform intermediate integer weights and genuinely mixed supports.
const face=[[0,1,2,3],[1,3,4,7],[0,2,4,6],[2,3,5,7],[0,1,6,7]];
const weight=[1,4,0,3,2],beta=4;
const e=(x,f)=>2*(f.reduce((s,i)=>s^((x>>i)&1),0));
for(let x=0;x<256;x++)for(let y=0;y<256;y++)for(let i=0;i<8;i++){
 const p=(1<<i)-1,z=(x&p)|(y&~p),w=(y&p)|(x&~p);
 let net=0,B=0;
 for(let j=0;j<face.length;j++){
  const f=face[j],k=f.filter(v=>v<i).length,dt=e(x,f)+e(y,f)-e(z,f)-e(w,f);
  if(k>0&&k<4)B++;else ck(dt===0);
  ck(Math.abs(dt)<=4);net+=weight[j]*dt;
 }
 ck(Math.abs(net)<=4*beta*B);
}
console.log(checks+' exact periodic cut, degree, and hybrid action tests');