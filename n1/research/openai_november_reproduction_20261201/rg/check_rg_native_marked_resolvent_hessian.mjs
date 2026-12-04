import assert from 'node:assert/strict';
const I=[[1,0,0],[0,1,0],[0,0,1]], rx=[[1,0,0],[0,0,-1],[0,1,0]], ry=[[0,0,1],[0,1,0],[-1,0,0]], rz=[[0,-1,0],[1,0,0],[0,0,1]];
const tr=a=>a[0][0]+a[1][1]+a[2][2], tp=a=>a[0].map((_,i)=>a.map(r=>r[i]));
const mm=(a,b)=>a.map(r=>tp(b).map(c=>r.reduce((s,x,k)=>s+x*c[k],0)));
const sc=(n,a)=>a.map(r=>r.map(x=>n*x)), add=(a,b)=>a.map((r,i)=>r.map((x,j)=>x+b[i][j]));
const norm=a=>a.flat().reduce((s,x)=>s+x*x,0);
const pmod=(a,n)=>(a%n+n)%n;
const n=5, base=[4,4];
const rotations=[I,rx,ry,rz,tp(rx),tp(ry),tp(rz)];
function step(x,d,seed) {
 const q=Math.abs(d)-1, y=x.slice(); y[q]+=Math.sign(d);
 const s=d>0?x:y, u=s.map(t=>pmod(t,n));
 let o=rotations[pmod(13*u[0]+71*u[1]+37*q+31*seed+5*u[0]*u[1],7)];
 if(d<0)o=tp(o);
 if(q===1&&u[1]===n-1)o=sc(-1,o);
 return [y,o];
}
function walk(p,seed) {let x=base.slice(), a=I;for(const d of p){const [y,b]=step(x,d,seed);x=y;a=mm(a,b)}return [x,a]}
const buckets=new Map();
function enumPaths(w,L) {if(L===0){const [x]=walk(w,0);const k=x.map(a=>pmod(a,n)).join();if(!buckets.has(k))buckets.set(k,[]);buckets.get(k).push(w);return}for(const a of [1,-1,2,-2])enumPaths([...w,a],L-1)}
for(let l=0;l<=5;l++)enumPaths([],l);
let checks=0,winding=0,nonflat=0;
for(let seed=0;seed<4;seed++)for(const ps of buckets.values()){
 let f=I.map(r=>r.map(()=>0)), sum=0, t=0;
 const data=ps.map((p,i)=>[...walk(p,seed),1+(i%3)]);
 for(const [x,a,u] of data){f=add(f,sc(u,a));sum+=u;assert.equal(norm(a),3);checks++}
 for(const [x,a,u] of data)for(const [y,b,v] of data){
  const defect=3-tr(mm(a,tp(b)));
  assert.equal(2*defect,norm(add(a,sc(-1,b))));checks++;
  if(x.join()!==y.join()){winding++}else if(defect>0){nonflat++}
  t+=u*v*defect;
 }
 assert.equal(3*sum*sum-norm(f),t);checks++;
}
assert.ok(winding>0&&nonflat>0);
for(let k=-6;k<=6;k++)for(let l=-6;l<=6;l++){
 const a=[[k,l,1],[l,-2,0],[1,0,k+l]], b=[[1,k,0],[0,2,l],[1,0,1]], c=[[0,1,l],[k,2,1],[1,l,0]];
 const F=mm(b,tp(b)), J=mm(c,tp(c)), R=add(F,J);
 const ra=mm(R,a), fa=mm(F,a), ja=mm(J,a);
 const diff=tr(mm(ra,ra))-tr(mm(fa,fa));
 assert.equal(diff,2*norm(mm(mm(tp(b),a),c))+norm(mm(mm(tp(c),a),c)));checks++;
 assert.equal(diff,2*tr(mm(fa,ja))+tr(mm(ja,ja)));checks++;
}
console.log({checks,winding,nonflat});
