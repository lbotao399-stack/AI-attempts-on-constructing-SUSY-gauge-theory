
"use strict";
const n=4,V=1<<n,X=1<<6,vals=[-2,-1,0,1,2],D=[1n,1n,3n,1n,1n],p=5n;
const bit=(m,j)=>!!(m&(1<<j)), pc=m=>{let n=0;while(m){m&=m-1;n++}return n},union=a=>a.reduce((a,b)=>a|b,0);
function zero(){return Array(X).fill(0n)}
function one(a=1n){const x=zero();x[0]=a;return x}
function sum(a,b){return a.map((x,i)=>x+b[i])}
function pm(a,b){let t=0;for(let i=0;i<6;i++)if(bit(a,i))t+=pc(b&((1<<i)-1));return t%2?-1n:1n}
const pairs=Array.from({length:X},(_,a)=>Array.from({length:X},(_,b)=>a&b?0n:pm(a,b)));
function mul(a,b){
 const c=zero();for(let i=0;i<X;i++)if(a[i])for(let j=0;j<X;j++)if(b[j]&&pairs[i][j])c[i|j]+=pairs[i][j]*a[i]*b[j];
 return c
}
function eq(a,b){return a.every((x,i)=>x===b[i])}
function expect(S,B,fn){
 let res=zero(),u=vals.map(_=>0);
 function f(i,w){if(i>=n){res=sum(res,fn(u).map(x=>x*w));return}
  if(!bit(S,i)){f(i+1,w);return}
  for(let j=0;j<vals.length;j++)if((!!bit(B,i))===(Math.abs(vals[j])>1)){u[i]=vals[j];f(i+1,w*D[j])}
 }
 f(0,1n); return res
}
let count=0; const ck=(x,m)=>{if(!x)throw Error(m);count++};
const specs=[
 [3,5,0], [6,10,0], [12,48,0], [9,20,0], [5,34,1], [10,33,1]
];
const m=specs.length;
for(let seed=0;seed<8;seed++){
 function at(j,u){
  const [S,W,t]=specs[j],src=Array.from({length:n},(_,i)=>i).filter(i=>bit(S,i));
  let z=one(1n+BigInt((u[src[0]]*u[src[1]]+seed+j+12)%4));
  if(j===2 && u[src[0]]===2&&u[src[1]]===-2)z[0]=0n;
  z[W]=BigInt((u[src[0]]+seed*j)%5-2);
  return z
 }
 const diff=(j,u)=>{let z=at(j,u);z[0]--;return z};
 function factorSet(B,S){let r=[],g=[];for(let j=0;j<m;j++){
  const [Z,_,t]=specs[j]; if(!t&&(Z&B))r.push(j);else if(bit(S,j))g.push(j)
 }return [r,g]}
 let raw=zero(), expanded=zero(), types=new Map;
 for(let b=0;b<V;b++){
  raw=sum(raw,expect(V-1,b,u=>specs.reduce((a,_x,j)=>mul(a,at(j,u)),one())));
  for(let a=0;a<1<<m;a++){
   const [r,g]=factorSet(b,a);
   if(r.some(j=>bit(a,j)))continue;
   const integrate=(R,G,u)=>[...R.map(j=>at(j,u)),...G.map(j=>diff(j,u))].reduce(mul,one());
   expanded=sum(expanded,expect(V-1,b,u=>integrate(r,g,u)));
   const parts=[];
   function join(S,B,R,G){
    for(let i=0;i<parts.length;i++)if(parts[i].S&S){
      const x=parts.splice(i--,1)[0];S|=x.S;B|=x.B;R|=x.R;G|=x.G
    }
    parts.push({S,B,R,G})
   }
   for(let j=0;j<n;j++)if(bit(b,j))join(1<<j,1<<j,0,0);
   for(const j of r)join(specs[j][0],0,1<<j,0);
   for(const j of g)join(specs[j][0],0,0,1<<j);
   let z=one(),U=0;
   for(const C of parts){
    ck(!(U&C.S),"component scopes disjoint");U|=C.S;
    const key=[C.S,C.B,C.R,C.G].join("/");
    if(!types.has(key))types.set(key,{...C,w:expect(C.S,C.B,u=>integrate(r.filter(j=>bit(C.R,j)),g.filter(j=>bit(C.G,j)),u))});
    z=mul(z,types.get(key).w)
   }
   z=z.map(x=>x*p**BigInt(n-pc(U)));
   // Exact conditional factorization of this term into joined polymers.
   ck(eq(z,expect(V-1,b,u=>integrate(r,g,u))),"same product Gaussian normalization");
  }
 }
 ck(eq(raw,expanded),"actual original expansion including every hard factor");
 let gas=zero(); const T=[...types.values()];
 function gs(j,S,w){gas=sum(gas,w.map(x=>x*p**BigInt(n-pc(S))));
  for(;j<T.length;j++)if(!(S&T[j].S))gs(j+1,S|T[j].S,mul(w,T[j].w))
 }
 gs(0,0,one());
 ck(eq(raw,gas),"joined compatibility gas includes full original Grassmann signs and contacts");
 // Preserve a genuine cubic interaction coefficient through the expansion.
 ck(eq(raw.slice(1),gas.slice(1)),"all original abelian coefficient labels retained");
}
globalThis.gasChecks=count;

console.log(globalThis.gasChecks);
