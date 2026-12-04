// Exact checks of centered Haar inversion and original-Wilson divergence flux.
// Polynomials on S^3 x S^3. The last replay is deliberately nonparallel.
import assert from 'node:assert/strict';
const N=8,zero=Array(N).fill(0),key=a=>a.join(','),ex=k=>k.split(',').map(Number);
const fct=n=>{let x=1n;for(let j=2;j<=n;j++)x*=BigInt(j);return x;};
const df=n=>{let x=1n;for(let j=n;j>1;j-=2)x*=BigInt(j);return x;};
const c=a=>a?new Map([[key(zero),BigInt(a)]]):new Map();
const mono=i=>{let q=zero.slice();q[i]=1;return new Map([[key(q),1n]]);};
const put=(r,k,x)=>{let p=(r.get(k)??0n)+x;if(p)r.set(k,p);else r.delete(k);};
const add=(p,q,a=1n)=>{let r=new Map(p);for(const [k,x] of q)put(r,k,a*x);return r;};
const sc=(p,a)=>{let r=new Map();for(const [k,x] of p)if(a*x)r.set(k,a*x);return r;};
const mul=(p,q)=>{let r=new Map();for(const [k,x] of p)for(const [l,y] of q){let s=ex(k),z=ex(l);put(r,key(s.map((v,i)=>v+z[i])),x*y);}return r;};
const x=Array.from({length:N},(_,i)=>mono(i));
const der=[[[1,-1],[0,1],[3,-1],[2,1]],[[2,-1],[3,1],[0,1],[1,-1]],[[3,-1],[2,-1],[1,1],[0,1]]];
const d=(p,e,a)=>{let r=new Map();for(const [k,w] of p){let z=ex(k);for(let i=0;i<4;i++){if(!z[e+i])continue;let v=z.slice(),[j,s]=der[a][i];v[e+i]--;v[e+j]++;put(r,key(v),BigInt(s*z[e+i])*w);}}return r;};
const slots=[0,4].flatMap(e=>[0,1,2].map(a=>[e,a]));
const lap=p=>slots.reduce((r,[e,a])=>add(r,d(d(p,e,a),e,a)),c(0));
const dot=(p,q)=>slots.reduce((r,[e,a])=>add(r,mul(d(p,e,a),d(q,e,a))),c(0));
function reduce(p){ // quotient by u_0^2=1-u_1^2-u_2^2-u_3^2 and v_0 analogue
 let r=new Map();const term=(z,w)=>{let e=[0,4].find(j=>z[j]>=2);if(e===undefined){put(r,key(z),w);return;}let y=z.slice();y[e]-=2;term(y,w);for(let j=1;j<=3;j++){y[e+j]+=2;term(y,-w);y[e+j]-=2;}};
 for(const [k,w] of p)term(ex(k),w);return r;
}
const fixed=2n**18n*fct(21), Hscale=fixed**2n;
function H(p){let r=0n;for(const [k,w] of p){let z=ex(k);if(z.some(v=>v%2))continue;let t=w;for(let e of [0,4]){const q=z.slice(e,e+4);const l=q.reduce((a,b)=>a+b,0)/2,s=2n**BigInt(l)*fct(l+1);if(fixed%s)throw Error("moment denominator");t*=q.reduce((a,v)=>a*df(v-1),fixed/s);}r+=t;}return r;}
function pw(p,k){let r=c(1);for(let i=0;i<k;i++)r=mul(r,p);return r;}
function trunc(phi,k,sg){let p=c(0);const F=fct(k);for(let j=0;j<=k;j++)p=add(p,pw(phi,j),F/fct(j)*BigInt(sg)**BigInt(j));return p;}
function normalizedInv(P,K){let lambdas=[...new Set(Array.from({length:K+1},(_,n)=>Array.from({length:K-n+1},(_,m)=>n*(n+2)+m*(m+2))).flat())].filter(Boolean).map(BigInt);
 const M=lambdas.reduce((a,b)=>a*b,1n);let rem=M,G=P,f=c(0);
 for(const l of lambdas){rem/=l;f=add(f,G,-rem);G=reduce(add(sc(G,l),lap(G)));}
 return [f,M,G];
}
const z=x.slice(0,4).reduce((p,v,i)=>add(p,mul(v,x[i+4])),c(0));
let checks=0;
for(let i=1;i<=4;i++){
  assert.equal(reduce(add(lap(pw(z,i)),add(sc(pw(z,i),2n*BigInt(i*(i+2))),i===1?c(0):sc(pw(z,i-2),-2n*BigInt(i*(i-1)))))).size,0);checks++;
}
for(const [phi,C,k,D] of [
 [z,x[0],1,1],
 [add(add(x[0],x[5],2n),z),add(x[1],mul(x[2],x[4]),-1n),1,2],
 [z,add(c(3),z,-2n),2,2]
]){
 const T=fct(k),p=trunc(phi,k,1),q=trunc(phi,k,-1);
 const hp=H(p),hpc=H(mul(p,C));
 const C0=add(sc(C,hp),c(hpc),-1n),P=reduce(mul(p,C0));
 assert.equal(H(P),0n);checks++;
 const [f,M,projection]=normalizedInv(P,D+2*k);
 assert.equal(projection.size,0);checks++;
 assert.equal(reduce(add(lap(f),sc(P,M),-1n)).size,0);checks++;
 const L=add(add(mul(q,lap(f)),dot(q,f)),mul(q,dot(phi,f)));
 const residual=add(sc(C0,M*T*T),L,-1n);
 const expected=add(mul(add(c(M*T*T),sc(mul(q,p),M),-1n),C0),mul(pw(sc(phi,-1n),k),dot(phi,f)),-1n);
 assert.equal(reduce(add(residual,expected,-1n)).size,0);checks++;
 assert.notEqual(reduce(mul(q,dot(phi,f))).size,0);checks++;
 // Exact nth weighted divergence Taylor cancellation on the full two-link law.
 const J=slots.map(([e,a])=>mul(q,d(f,e,a)));
 const div=slots.reduce((v,[e,a],j)=>add(v,d(J[j],e,a)),c(0));
 const drift=slots.reduce((v,[e,a],j)=>add(v,mul(d(phi,e,a),J[j])),c(0));
 for(let j=0;j<=3;j++){
   let x=H(mul(pw(phi,j),div));
   if(j)x+=BigInt(j)*H(mul(pw(phi,j-1),drift));
   assert.equal(x,0n);checks++;
 }
}
console.log(checks+' exact paired flux identities, including nonparallel original-Wilson Taylor checks');
