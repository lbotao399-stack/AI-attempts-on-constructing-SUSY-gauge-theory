import assert from 'node:assert/strict';
const add=(a,b)=>a.map((r,i)=>r.map((x,j)=>x+b[i][j]));
const tr=a=>a[0].map((_,i)=>a.map(r=>r[i]));
const mul=(a,b)=>a.map(r=>tr(b).map(c=>r.reduce((s,x,j)=>s+x*c[j],0n)));
const I=[[1n,0n],[0n,1n]], pow=(a,i)=>{let v=I;while(i-->0)v=mul(v,a);return v;};
const det=([[a,b],[c,d]])=>a*d-b*c;
const inv=([[a,b],[c,d]])=>{const denom=a*d-b*c;assert.ok(denom===1n||denom===-1n);return [[d/denom,-b/denom],[-c/denom,a/denom]];};
const N0=[[2n,1n],[1n,1n]];
const fam=[I,[[2n,1n],[1n,1n]],[[1n,1n],[1n,2n]],[[5n,2n],[2n,1n]],[[2n,-1n],[-1n,1n]]];
let checks=0;
for(const A of fam)for(const B of fam)for(const C of fam)for(let n=1;n<=4;n++){
 const cluster=[A,B,C,B,A].slice(0,n), h=cluster.reduce((a,f)=>mul(f,a),I);
 const g=cluster.reduce((a,f,j)=>{
  const Q=pow(N0,n-j-1), Gj=mul(f,inv(N0));
  return mul(mul(mul(Q,Gj),inv(Q)),a);
 },I);
 assert.deepEqual(g,mul(h,pow(inv(N0),n)));checks++;
 const X=mul(A,B), H=mul(mul(X,C),tr(X));
 assert.deepEqual(H,tr(H));assert.ok(H[0][0]>0n&&det(H)>0n);checks+=2;
}
const match=(indices,cb,pairs=[])=>{if(!indices.length){cb(pairs);return;}for(let k=1;k<indices.length;k++)match(indices.slice(1,k).concat(indices.slice(k+1)),cb,[...pairs,[indices[0],indices[k]]]);};
for(const grades of [[3,3,2],[3,3,4],[3,3,2,2],[3,3,4,2],[3,3,2,2,2]]){
 const all=grades.flatMap((g,c)=>Array(g).fill(c));
 match(all,edges=>{
  if(edges.some(([a,b])=>a===b&&a<2))return;
  const adj=grades.map(()=>new Set());
  for(const [a,b] of edges)if(a!==b){adj[a].add(b);adj[b].add(a);}
  const s=new Set([0]),queue=[0];for(const a of queue)for(const v of adj[a])if(!s.has(v)){s.add(v);queue.push(v);}
  assert.ok(s.has(1));checks++;
  if(s.size>2){assert.ok(edges.filter(([a,b])=>a!==b&&s.has(a)&&s.has(b)).length>=4);checks++;}
 });
}
const bad=fam[1], r=add(I,bad);assert.ok(det(r)>0n);
console.log({checks});
