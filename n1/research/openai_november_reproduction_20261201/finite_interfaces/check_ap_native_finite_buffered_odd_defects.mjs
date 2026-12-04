import assert from 'node:assert/strict';
let checks=0;const ok=x=>{assert.ok(x);checks++};
function enumPair(active,pair,sign,visit){
 if(active.length===0){visit(pair,sign);return}
 for(let k=1;k<active.length;k++){const a=active[0],b=active[k];pair.push([a,b]);enumPair(active.filter((_,j)=>j!==0&&j!==k),pair,k%2?sign:-sign,visit);pair.pop()}
}
for(const order of [[0,1,2,3],[2,0,3,1],[0,2,1,3]]){
 const size=[3,3,4,2],vs=order.flatMap(j=>Array(size[j]).fill(j)), active=vs.map((_,i)=>i);
 let n=0, disconnected=0;
 enumPair(active,[],1,(p,sgn)=>{
  if(p.some(([i,j])=>vs[i]===vs[j]&&vs[i]<2))return;
  const reach=new Set([0]);let last=0;
  while(last!==reach.size){last=reach.size;for(const [i,j] of p){if(reach.has(vs[i])||reach.has(vs[j])){reach.add(vs[i]);reach.add(vs[j]);}}}
  ok(reach.has(1));
  const cross=p.filter(([i,j])=>vs[i]!==vs[j]&&reach.has(vs[i])).length;
  if(reach.size>2)ok(cross>=4);
  else {
   disconnected++;
   const localSign=s=>{let k=0;for(let i=0;i<s.length;i++)for(let j=i+1;j<s.length;j++){const [a,b]=s[i], [c,d]=s[j];if(a<c&&c<b&&b<d)k++;}return k%2?-1:1};
   const A=p.filter(([i])=>vs[i]<2),B=p.filter(([i])=>vs[i]>=2);
   ok(localSign(A)*localSign(B)===sgn);
  }
  n++;
 });
 ok(n>0);ok(disconnected>0);
}
for(const ns of [[2,4,4],[4,2,2],[2,2,2,2]]){
 const vs=ns.flatMap((d,j)=>Array(d).fill(j));
 enumPair(vs.map((_,i)=>i),[],1,p=>{
  const e=p.filter(([i,j])=>vs[i]!==vs[j]);
  ok(e.length!==1);
  for(let i=0;i<ns.length;i++)ok(e.filter(([a,b])=>vs[a]===i||vs[b]===i).length%2===0);
 });
}
const P=101, f=x=>((x%P)+P)%P, I=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>+(i===j)));
const invscalar=a=>{for(let i=1;i<P;i++)if(f(i*a)===1)return i;throw Error("singular")};
const tr=A=>A[0].map((_,j)=>A.map(row=>row[j]));
const mul=(A,B)=>A.map(row=>tr(B).map(col=>f(row.reduce((s,a,i)=>s+a*col[i],0))));
const add=(A,B)=>A.map((row,i)=>row.map((a,j)=>f(a+B[i][j])));
const neg=A=>A.map(row=>row.map(a=>f(-a)));
function inv(A){
 const n=A.length,C=A.map((r,i)=>[...r,...I(n)[i]]);
 for(let i=0;i<n;i++){const j=C.findIndex((r,j)=>j>=i&&r[i]!==0);if(j<0)return null;[C[i],C[j]]=[C[j],C[i]];
  const z=invscalar(C[i][i]);C[i]=C[i].map(a=>f(z*a));
  for(let k=0;k<n;k++)if(k!==i){const a=C[k][i];C[k]=C[k].map((v,j)=>f(v-a*C[i][j]));}
 }
 return C.map(r=>r.slice(n));
}
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const matrices=(i,j,F)=>Array.from({length:i},(_,a)=>Array.from({length:j},(_,b)=>f(F(a,b))));
for(let n=4;n<=8;n++){
 const B=matrices(n,n,(i,j)=>(i===j?9:0)+(3*i+7*j)%12), Bi=inv(B);ok(!!Bi);
 const E=I(n).map(r=>r.slice(0,2)),L=mul(Bi,E),R=mul(tr(E),Bi);
 for(let t=0;t<35;t++){
  const M=[[t,1],[2,3*t]], Bn=add(B,mul(E,mul(M,tr(E)))), Bni=inv(Bn);if(!Bni)continue;
  const F=inv(add(I(2),mul(tr(E),mul(L,M))));ok(!!F);
  const D=neg(mul(L,mul(M,mul(F,R))));
  ok(same(Bni,add(Bi,D)));
  const A=matrices(n,n,(i,j)=>(i===j?5:0)+(i+2*j)%7), U=E,V=tr(E), dA=mul(U,mul(M,V));
  const actual=add(mul(add(A,dA),add(Bi,D)),neg(mul(A,Bi)));
  const by=add(add(mul(dA,Bi),mul(A,D)),mul(dA,D));ok(same(actual,by));
 }
}
console.log(checks+" exact Wick factorization, parity, and fixed-support inverse assertions");
