const abs=x=>x<0n?-x:x;
const gcd=(a,b)=>b?gcd(b,a%b):abs(a);
const q=(n,d=1n)=>{n=BigInt(n);d=BigInt(d);if(!d)throw Error("zero divisor");let g=gcd(n,d)*(d<0n?-1n:1n);return [n/g,d/g]};
const add=(a,b)=>q(a[0]*b[1]+a[1]*b[0],a[1]*b[1]),neg=a=>q(-a[0],a[1]),sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>q(a[0]*b[1],a[1]*b[0]),eq=(a,b)=>sub(a,b)[0]===0n, ge=(a,b)=>sub(a,b)[0]>=0n;
const z=q(0),o=q(1),I=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?o:z)),t=A=>A[0].map((_,i)=>A.map(r=>r[i])),dot=(v,w)=>v.reduce((s,x,i)=>add(s,mul(x,w[i])),z),mv=(A,v)=>A.map(r=>dot(r,v)),mm=(A,B)=>t(t(B).map(v=>mv(A,v))),vec=(a,b,f)=>a.map((x,i)=>f(x,b[i])),mat=(A,B,f)=>A.map((v,j)=>vec(v,B[j],f)), scale=(v,s)=>v.map(x=>mul(x,s));
function sol(A,r){let M=A.map((row,i)=>[...row,r[i]]),n=M.length;for(let i=0;i<n;i++){let k=M.findIndex((row,j)=>j>=i&&!!row[i][0]);if(k<0)return null;[M[i],M[k]]=[M[k],M[i]];M[i]=M[i].map(x=>div(x,M[i][i]));for(let j=0;j<n;j++)if(j!==i)M[j]=vec(M[j],scale(M[i],M[j][i]),sub)}return M.map(r=>r[n]);}
const sq=x=>mul(x,x);


const R=(n,f)=>Array.from({length:n},(_,i)=>f(i));
const sum=v=>v.reduce(add,z);
let checks=0;
const ok=x=>{if(!x)throw Error('failed at '+checks);checks++};
for(let seed=0;seed<192;seed++){
 const n=11,r=R(n,i=>q((i*5+seed)%9,9)),b=R(n,i=>q((seed+2*i)%5+3,7)),T=R(n,i=>q((17*i+11*seed)%31+2,13)),f=R(n,i=>q((seed*i+3*i*i)%33-16,7));
 const raw=R(n,i=>mul(mul(r[i],b[i]),T[i])),total=sum(raw),pi=raw.map(x=>div(x,total));
 const prop=(i,j)=>Math.min((i-j+n)%n,(j-i+n)%n)<=2?q(1,5):z;
 const P=R(n,i=>{const p=R(n,j=>i===j?z:mul(prop(i,j),mul(mul(r[j],b[j]),ge(T[j],T[i])?o:div(T[j],T[i]))));p[i]=sub(o,sum(p));return p;});
 for(let i=0;i<n;i++){ok(eq(sum(P[i]),o));for(let j=0;j<n;j++)ok(eq(mul(pi[i],P[i][j]),mul(pi[j],P[j][i])));}
 const mf=mv(P,f),mean=dot(pi,f);ok(eq(dot(pi,mf),mean));ok(ge(dot(pi,f.map(sq)),dot(pi,mf.map(sq))));
 const energy=div(sum(R(n,i=>sum(R(n,j=>mul(mul(pi[i],P[i][j]),sq(sub(f[i],f[j]))))))),q(2));
 for(let i=0;i<n;i++){
  const ix=[i,(i+1)%n,(i+2)%n];if(ix.some(j=>!pi[j][0]))continue;
  const mass=sum(ix.map(j=>pi[j])), cond=ix.map(j=>div(pi[j],mass)), val=ix.map(j=>f[j]), variance=sub(dot(cond,val.map(sq)),sq(dot(cond,val)));
  const minProduct=ix.reduce((g,j)=>ix.reduce((v,k)=>{const ratio=div(P[j][k],div(pi[k],mass));return ge(ratio,v)?v:ratio},g),o);
  ok(ge(energy,mul(mul(minProduct,mass),variance)));
 }
}
console.log(JSON.stringify({checks,finite_circles:192}));