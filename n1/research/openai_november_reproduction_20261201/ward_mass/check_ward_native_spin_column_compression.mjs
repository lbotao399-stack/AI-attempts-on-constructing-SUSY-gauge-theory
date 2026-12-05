// Exact spin-column compression check. Node, no dependencies.
const p=1009, M=x=>((x%p)+p)%p, add=(A,B)=>A.map((r,i)=>r.map((x,j)=>M(x+B[i][j]))), I=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>+(i===j))), mul=(A,B)=>A.map(r=>B[0].map((_,j)=>M(r.reduce((s,x,k)=>s+x*B[k][j],0))));
function pow(a,e){let r=1;for(;e;e>>=1,a=M(a*a))if(e&1)r=M(r*a);return r}
function elim(A,B){const n=A.length, k=B[0].length, E=A.map((r,i)=>r.concat(B[i]));let d=1;
for(let j=0;j<n;j++){let i=E.findIndex((r,i)=>i>=j&&r[j]);if(i<0)return [0,null];
if(j!==i){[E[i],E[j]]=[E[j],E[i]];d=M(-d)}
const v=E[j][j];d=M(d*v);const w=pow(v,p-2);for(let k=j;k<E[j].length;k++)E[j][k]=M(E[j][k]*w);
for(let i=0;i<n;i++)if(i!==j){const k=E[i][j];for(let l=j;l<E[i].length;l++)E[i][l]=M(E[i][l]-k*E[j][l]);}}
return [d,E.map(r=>r.slice(n,n+k))];}
let seed=10;const rnd=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%p};let checks=0, singular=0;
const ck=(a,b)=>{if(JSON.stringify(a)!==JSON.stringify(b))throw Error("rank projection mismatch");checks++};
for(let sample=0;sample<128;sample++){const n=3*(1+sample%8),V=Array.from({length:n},(_,i)=>Array.from({length:2*n},(_,j)=>j===2*i?1:j===2*i+1?M(Math.floor(i/3)%2?-1:1):0));
const U=Array.from({length:2*n},()=>Array.from({length:n},rnd)),B=Array.from({length:2*n},()=>Array.from({length:3},rnd));
if(sample%11===0)for(let j=0;j<n;j++){U[0][j]=M(-(j===0?1:0)-U[1][j])}
const [d,X]=elim(add(I(2*n),mul(U,V)),B),[e,Y]=elim(add(I(n),mul(V,U)),mul(V,B));ck(d,e);
if(!d){singular++;continue}ck(mul(V,X),Y);
const R=Array.from({length:5},()=>Array.from({length:n},rnd));ck(mul(mul(R,V),X),mul(R,Y));}
if(singular<10)throw Error("missing singular controls");
console.log({checks,singular,prime:p});
