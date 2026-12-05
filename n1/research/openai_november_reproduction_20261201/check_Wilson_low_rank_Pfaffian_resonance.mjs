import assert from 'node:assert/strict';
const p=1009;
const F=x=>(x%p+p)%p;
function inv(x){assert(F(x));let r=1;for(let i=0;i<p-2;i++)r=F(r*x);return r}
function pf(a){
 if(!a.length)return 1;
 let out=0;
 for(let j=1;j<a.length;j++){
  const b=a.filter((_,i)=>i!==0&&i!==j).map(r=>r.filter((_,i)=>i!==0&&i!==j));
  out=F(out+(j%2?1:-1)*a[0][j]*pf(b));
 }
 return out;
}
function zip(a,b,k){return a.map((r,i)=>r.map((v,j)=>F(v+k*b[i][j])))}
function mat(n,f){return Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>F(f(i,j))))}
function wedge(u,v){return mat(u.length,(i,j)=>u[i]*v[j]-v[i]*u[j])}
function mul(a,b){return a.map(r=>b[0].map((_,j)=>F(r.reduce((s,v,k)=>s+v*b[k][j],0))))}
function tr(a){return a.map((r,i)=>r[i]).reduce((x,y)=>F(x+y),0)}
function inverse(a){const n=a.length;let b=a.map((r,i)=>[...r,...Array.from({length:n},(_,j)=>+(i===j))]);for(let i=0;i<n;i++){let j=b.findIndex((r,j)=>j>=i&&r[i]);if(j<0)return null;[b[i],b[j]]=[b[j],b[i]];let q=inv(b[i][i]);b[i]=b[i].map(x=>F(q*x));for(let k=0;k<n;k++)if(k!==i){let t=b[k][i];b[k]=b[k].map((v,j)=>F(v-t*b[i][j]));}}return b.map(r=>r.slice(n));}
function diffs(y,k){for(let i=0;i<k;i++)y=y.slice(1).map((x,j)=>F(x-y[j]));return y;}
let checks=0,singular=0,seed=811;const rnd=()=>{seed=(48271*seed)%2147483647;return seed%p};
for(let rep=0;rep<112;rep++){
 const n=8; const r=rep%5;
 let m=mat(n,(i,j)=>i<j?rnd():0);m=mat(n,(i,j)=>m[i][j]-m[j][i]); if(!pf(m))continue;
 let E=mat(n,()=>0);
 if(rep%7===1){ // Congruence of paired block whose first r blocks vanish exactly at z=1.
  let d=Array.from({length:n/2},()=>rnd()||1);
  let L=mat(n,(i,j)=>i>j?rnd():+(i===j));
  let LT=mat(n,(i,j)=>L[j][i]);
  const blocks=k=>mat(n,(i,j)=>+(j===(i^1))*(i%2?-1:1)*d[i>>1]*((i>>1)<k));
  m=mul(mul(L,blocks(n/2)),LT);E=mul(mul(L,blocks(r)),LT).map(a=>a.map(x=>F(-x)));
 }else for(let i=0;i<r;i++)E=zip(E,wedge(Array.from({length:n},rnd),Array.from({length:n},rnd)),1);
 const a=Array.from({length:n},rnd),b=Array.from({length:n},rnd), Xi=wedge(b,a);
 const ps=[],hs=[];
 for(let z=0;z<2*r+11;z++){
  const mz=zip(m,E,z),Q=pf(mz);
  const H=F((pf(zip(mz,Xi,1))-pf(zip(mz,Xi,-1)))*inv(2));
  ps.push(Q); hs.push(H);
  assert.equal(pf(zip(mz,Xi,3)),F(Q+3*H));checks++;
  let G=inverse(mz);
  if(G){
   const exact=F(Q*tr(mul(G,Xi))*inv(2));
   assert.equal(H,exact); checks++;
   assert.equal(F(Q*Q),F(pf(m)*pf(m)*detRelative(m,E,z)));checks++;
  }else{assert.equal(Q,0);singular++;checks++;}
 }
 for(let d of diffs(ps,r+1).concat(diffs(hs,r+1))){assert.equal(d,0);checks++;}
}
function detRelative(m,E,z){
 const n=m.length, product=mul(inverse(m),E);
 let a=zip(mat(n,(i,j)=>+(i===j)),product,z),d=1;
 for(let i=0;i<n;i++){
  let j=a.findIndex((r,j)=>j>=i&&r[i]);if(j<0)return 0;
  if(j!==i){[a[i],a[j]]=[a[j],a[i]];d=F(-d);}
  let h=a[i][i], q=inv(h);d=F(d*h);
  for(let k=i+1;k<n;k++){const t=F(q*a[k][i]);for(let j=i;j<n;j++)a[k][j]=F(a[k][j]-t*a[i][j]);}
 }return d;
}
assert(singular>=12);console.log(JSON.stringify({checks,singular}));
