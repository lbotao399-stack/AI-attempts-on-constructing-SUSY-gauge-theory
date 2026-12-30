'use strict';
// Exact integer replay; no eigenvalue estimates are claimed from these checks.
const assertion=(x,label)=>{if(!x)throw Error(label)};
const masks=n=>1<<n;
const basis=(n,j)=>{const v=Array(masks(n)).fill(0n);v[j]=1n;return v;};
const zeros=n=>Array(masks(n)).fill(0n);
const parity=(u,v)=>{let t=0;for(let i=0;u>>i;i++)if(u&(1<<i))for(let j=0;j<i;j++)if(v&(1<<j))t^=1;return t?-1n:1n;};
function wedge(a,b) {
  const out=a.map(()=>0n);
  for(let i=0;i<a.length;i++)if(a[i])for(let j=0;j<b.length;j++)if(b[j]&&!(i&j))
     out[i|j]+=parity(i,j)*a[i]*b[j];
  return out;
}
function exterior(n,rows){return rows.reduce((p,row)=>{
  const q=zeros(n);for(let j=0;j<n;j++)q[1<<j]=row[j];return wedge(p,q);
},basis(n,0));}
function gaussian(n,lambdas){return lambdas.reduce((p,val,j)=>{
  const q=basis(n,0);q[3<<(2*j)]=-val;return wedge(p,q);
},basis(n,0));}
function dot(a,b){return a.reduce((s,v,j)=>s+v*b[j],0n);}
function determinant(A){
 const n=A.length;
 if(!n)return 1n;
 const M=A.map(row=>row.slice());let d=1n,s=1n;
 for(let i=0;i<n-1;i++){
   let a=i; while(a<n&&M[a][i]===0n)a++;
   if(a===n)return 0n;
   if(a!==i){[M[i],M[a]]=[M[a],M[i]];s=-s;}
   const p=M[i][i];
   for(let j=i+1;j<n;j++)for(let k=i+1;k<n;k++){
     const z=M[j][k]*p-M[j][i]*M[i][k];assertion(z%d===0n,"nonexact Bareiss");M[j][k]=z/d;
   }
   for(let j=i+1;j<n;j++)M[j][i]=0n;
   d=p;
 }
 return s*M[n-1][n-1];
}

const n=8, k=2; // K={0,1}, W={2,...,7}
const g=gaussian(n,[0n,2n,3n,5n]), gW=gaussian(n-k,[2n,3n,5n]);
const id=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?1n:0n));
const coefficient=rows=>wedge(exterior(n,rows),g)[255];
assertion(coefficient([id[0],id[1]])===-30n,"threshold saturation");
assertion(coefficient([id[0],id[2]])===0n,"threshold rank defect");
assertion(coefficient([id[0],id[1],id[2],id[4]])===0n,"top K alone insufficient");
assertion(coefficient([id[0],id[1],id[2],id[3]])===15n,"higher-degree saturation");
assertion(coefficient(id)===1n,"complete saturation");
for(let mark=0;mark<256;mark++){
 const P=basis(n,mark);
 const projected=Array.from({length:64},(_,j)=>P[(j<<2)|3]);
 assertion(wedge(P,g)[255]===wedge(projected,gW)[63],"top-kernel coefficient projection");
}
let state=19;
const rand=()=>{state=(state*48271)%2147483647;return BigInt(state%9-4);};
let cases=0;
for(let p=0;p<=4;p++){
 const optimum=[5n,3n,2n,0n].slice(0,4-p).reduce((a,b)=>a*b,1n);
 for(let t=0;t<36;t++){
   const rows=Array.from({length:2*p},()=>Array.from({length:n},rand));
   const exact=coefficient(rows);
   const gram=determinant(rows.map(r=>rows.map(s=>dot(r,s))));
   assertion(exact*exact<=gram*optimum*optimum,"sharp Gram/complementary singular-value bound");
   for(const epsilon of [1n,2n,7n]){
     const floor=[5n,3n,2n,0n].reduce((a,b)=>a*(b>epsilon?b:epsilon),1n);
     assertion(optimum*epsilon**BigInt(p)<=floor,"division-free floor bound");
   }
   cases++;
 }
 if(p)assertion(coefficient(id.slice(0,2*p))**2n===optimum**2n,"sharp bound attained");
}

// Original thermal Wilson flat toron in the seam-only gauge. Spatial links
// and all non-seam temporal links are identity. At the seam Ad(P)=diag(-1,-1,1),
// multiplied by the physical fermion antiperiodic sign.
const L=4, V=L**4;
function shift(x,mu) {const s=L**mu;return x+(Math.floor(x/s)%L===L-1?1-L:1)*s;}
let zeroDim=0;
for(let color=0;color<3;color++){
 const v=Array(V).fill(0);v[0]=1;const queue=[0];let consistent=true;
 for(let l=0;l<queue.length;l++){
   const x=queue[l];
   for(let mu=0;mu<4;mu++){
     const y=shift(x,mu), seam=mu===3&&Math.floor(x/L**3)===L-1;
     const a=seam&&color===2?-v[x]:v[x];
     if(!v[y]){v[y]=a;queue.push(y);}else if(v[y]!==a)consistent=false;
   }
 }
 assertion(queue.length===V,"torus not connected");
 assertion(consistent===(color<2),"wrong flat color kernel");
 if(consistent)zeroDim+=4;
}
assertion(zeroDim===8,"wrong Wilson kernel rank");
const good=Array.from({length:8},(_,j)=>id[j]), neutral=good.map(row=>row.map(()=>0n));
assertion(determinant(good)===1n&&determinant(neutral)===0n,"wrong threshold projection ranks");
