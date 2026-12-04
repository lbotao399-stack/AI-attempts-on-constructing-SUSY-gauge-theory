import assert from 'node:assert/strict';
let cnt=0;
const eq=(a,b)=>{assert.deepStrictEqual(a,b);cnt++;},ok=x=>{assert(x);cnt++;};
const g=(a,b)=>b?g(b,a%b):a<0n?-a:a;
const q=(a,b=1)=>{a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b;}const c=g(a,b);return [a/c,b/c];};
const add=([a,b],[c,d])=>q(a*d+b*c,b*d),sub=([a,b],[c,d])=>q(a*d-b*c,b*d),mul=([a,b],[c,d])=>q(a*c,b*d),z=q(0),o=q(1);
const sum=x=>x.reduce(add,z),rng=n=>Array.from({length:n},(_,i)=>i);
for(const N of [3,4,5]){
 const V=N**4, adj=rng(4*V).map(()=>new Set()), faces=[];
 const link=(i,a)=>4*i+a;
 const shift=(i,a)=>{const stride=N**a,k=Math.floor(i/stride)%N;return k===N-1?i-(N-1)*stride:i+stride;};
 for(let i=0;i<V;i++)for(let a=0;a<4;a++)for(let b=a+1;b<4;b++){
  const s=[link(i,a),link(shift(i,a),b),link(shift(i,b),a),link(i,b)];
  eq(new Set(s).size,4);faces.push(s);
  for(const j of s)for(const k of s)if(j!==k)adj[j].add(k);
 }
 const col=[];
 for(let i=0;i<adj.length;i++){
  ok(adj[i].size<=18);const used=new Set(Array.from(adj[i]).map(j=>col[j]));col[i]=rng(19).find(j=>!used.has(j));
  ok(col[i]!==undefined);
 }
 for(const s of faces)eq(new Set(s.map(j=>col[j])).size,4);
}
for(let r=-5;r<=5;r++)for(let s=-4;s<=4;s++){
 const probs=[q(1,3),q(2,5),q(3,4)],mu=probs.map(p=>sub(mul(q(2),p),o)),v=mu.map(p=>sub(o,mul(p,p)));
 const L=[q(r,4),q(2,7),q(s+1,6),q(-2,3)],R=[q(s,5),q(r-1,2),q(3,5),q(-1,4)];
 const weight=(a)=>a.reduce((w,x,i)=>mul(w,x===1?probs[i]:sub(o,probs[i])),o);
 const lin=(a,L)=>sum([L[0],...a.map((x,i)=>mul(x,L[i+1]))]);
 const nrm=lin(mu,L),nrr=lin(mu,R);
 const a=mu.map((_,i)=>add(mul(nrr,L[i+1]),mul(nrm,R[i+1])));
 const aa=mu.map((_,i)=>add(a[i],mul(q(-2),mul(mu[i],mul(L[i+1],R[i+1])))));
 const b=mu.flatMap((_,i)=>mu.slice(i+1).map((_,k)=>{const j=i+1+k;return [i,j,add(mul(L[i+1],R[j+1]),mul(L[j+1],R[i+1]))];}));
 const F=rng(8).map(k=>{const s=rng(3).map(i=>k&(1<<i)?1:-1),vals=s.map(x=>q(x));return [weight(s),mul(lin(vals,L),lin(vals,R))];});
 const ev=sum(F.map(([p,x])=>mul(p,x)));
 eq(ev,add(mul(nrm,nrr),sum(v.map((x,i)=>mul(x,mul(L[i+1],R[i+1]))))));
 eq(sum(F.map(([p,x])=>mul(p,mul(sub(x,ev),sub(x,ev))))),
    add(sum(v.map((x,i)=>mul(x,mul(aa[i],aa[i])))),sum(b.map(([i,j,x])=>mul(mul(v[i],v[j]),mul(x,x))))));
}
console.log(cnt+" exact center-color and cofactor projection checks");
