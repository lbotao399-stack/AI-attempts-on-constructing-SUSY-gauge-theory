// Exact algebra for native separated profiles and adjacent-time AP jets.
import assert from 'node:assert/strict';
let checks=0;
const is=x=>{assert.ok(x);checks++}, eq=(x,y)=>{assert.equal(x,y);checks++};
const sum=x=>x.reduce((a,b)=>a+b,0n);
const prod=x=>x.reduce((a,b)=>a*b,1n);
const idx=n=>Array.from({length:n},(_,i)=>i);
const pow=(a,n)=>a**BigInt(n);
const bin=(n,k)=>k<0||k>n?0n:k===0?1n:BigInt(n)*bin(n-1,k-1)/BigInt(k);
function det(A){
 if(A.length===0)return 1n;
 return sum(A[0].map((v,j)=>(j%2?-1n:1n)*v*det(A.slice(1).map(r=>r.filter((_,i)=>i!==j)))));
}
function* subsets(N,q,k=0,a=[]){
 if(!q){yield a;return;}
 for(let j=k;j<=N-q;j++)yield*subsets(N,q-1,j+1,[...a,j]);
}
for(let q=1;q<=4;q++)for(let fixture=0;fixture<13;fixture++){
 const cc=idx(2*q).map(j=>BigInt(4+j+(fixture%4)));
 const d=BigInt(13+fixture),N=2*(14+fixture);
 const a=cc.map(c=>pow(c,N)+pow(d,N));
 const dd=prod(a);
 const ww=a.map(w=>dd/w);
 // On actual rational exponential coefficient bases the AP weights
 // have common positive denominator dd and numerator d^N.
 const tp=idx(q).map(j=>2+2*j+(fixture%3)),max=tp.at(-1);
 const scaled=tp.map(t=>cc.map(c=>pow(c,t)*pow(d,max-t)));
 const jet=idx(q).map(r=>cc.map(c=>pow(c-d,r)*pow(d,q-1-r)));
 for(let k=0;k<cc.length;k++)for(let r=0;r<q;r++){
   const c=cc[k],t=tp[0];
   const direct=sum(idx(r+1).map(j=>(r-j)%2?-bin(r,j)*pow(c,t+j)*pow(d,r-j):bin(r,j)*pow(c,t+j)*pow(d,r-j)));
   eq(direct,pow(c,t)*pow(c-d,r));
 }
 for(const matrix of [scaled,jet]){
  const G=matrix.map(v=>matrix.map(w=>sum(v.map((x,i)=>x*w[i]*ww[i]))));
  const cb=sum([...subsets(cc.length,q)].map(S=>{
    const z=det(matrix.map(v=>S.map(i=>v[i])));
    return z*z*prod(S.map(i=>ww[i]));
  }));
  eq(det(G),cb);
  for(let r=1;r<=q;r++)is(det(G.slice(0,r).map(row=>row.slice(0,r)))>0n);
 }
 for(const ss of subsets(cc.length,q)){
  const v=prod(ss.flatMap((a,k)=>ss.slice(k+1).map(b=>cc[b]-cc[a])));
  eq(det(jet.map(row=>ss.map(a=>row[a]))),v*pow(d,q*(q-1)/2));
 }
}
let paths=0;
const cyclic=(N,a,b)=>Math.min((a-b+N)%N,(b-a+N)%N);
for(const N of [24,48,72])for(let L=1;L<=3;L++){
 const t=Math.floor(N/4),end=N-t;
 for(const S of subsets(Math.floor(N/3),L)){
  const v=[t,...S.map(s=>3*s),end];
  const e=v.slice(1).map((x,i)=>cyclic(N,x,v[i]));
  is(Math.max(...e)*(L+1)>=cyclic(N,t,end));paths++;
 }
}
for(let r=0;r<=9;r++)for(let s=0;s<=9;s++){
 eq((1+r)+(1+s),2+r+s);
 eq((4+r)+(4+s),8+r+s);
 const R=Math.max(r,s);
 is((1+r)*(4+R)<=(1+R)*(4+r));
 is((1+s)*(4+R)<=(1+R)*(4+s));
 is((2+r+s)*(4+R)<=(1+R)*(8+r+s));
}
console.log({checks,paths});
