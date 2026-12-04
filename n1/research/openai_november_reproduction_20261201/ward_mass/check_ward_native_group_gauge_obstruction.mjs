// Exact periodic isoperimetry, split-face packing and gauge randomization fixtures.
import assert from 'node:assert/strict';
const ck=x=>{assert(x);tests++};
let tests=0;
for(let n=3;n<=4;n++)for(let a=1;a<1<<(n*n);a++){
 let b=0,size=0;
 for(let y=0;y<n;y++)for(let x=0;x<n;x++){
  const v=(a>>(x+n*y))&1;size+=v;
  b+=v^((a>>(((x+1)%n)+n*y))&1);
  b+=v^((a>>(x+n*((y+1)%n)))&1);
 }
 if(4*size<=n*n)ck(b*b>=16*size);
}
let rng=49238;
const next=()=>{rng=(Math.imul(rng,1664525)+1013904223)>>>0;return rng};
for(let n=4;n<=22;n++)for(const B of [1,Math.floor(n/2),Math.floor(n*n/4)]){
 const V=n**3, index=(x,y,z)=>(x%n)+n*(y%n)+n*n*(z%n), shuffled=Array.from({length:V},(_,i)=>i);
 for(let j=V-1;j>0;j--){const p=next()%(j+1); [shuffled[j],shuffled[p]]=[shuffled[p],shuffled[j]]}
 const group=Array(V);shuffled.forEach((id,j)=>group[id]=Math.floor(j/B));
 const faces=[];
 for(let x=0;x<n;x++)for(let y=0;y<n;y++)for(let z=0;z<n;z++){
  const p=index(x,y,z); for(const [Y,Z] of [[y+1,z],[y,z+1]]){
   const q=index(x,Y,Z);
   if(group[p]!==group[q])faces.push([p,q,index(x+1,y,z),index(x+1,Y,Z)]);
  }
 }
 ck(faces.length**2*B>=4*V*V);
 const used=new Set();let chosen=0;
 for(const f of faces){if(f.some(p=>used.has(p)))continue;f.forEach(p=>used.add(p));chosen++;}
 ck(32*chosen>=faces.length);ck(used.size===4*chosen);
}
const Q8=Array.from({length:8},(_,i)=>Array.from({length:4},(_,j)=>(i%4===j?(i<4?1:-1):0)));
const one=Q8[0],inv=([a,b,c,d])=>[a,-b,-c,-d];
const mul=([a,b,c,d],[e,f,g,h])=>[a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e];
for(let j=0;j<2048;j++){
 const groups=Array.from({length:4},()=>next()>>>27&3);
 const G=groups.findIndex((g,i)=>g!==groups[(i+3)%4]);if(G<0)continue;
 const U=Array.from({length:4},()=>Q8[next()>>>12&7]);
 // Vertex G touches edges G-1 (incoming) and G (outgoing); only the latter is in its witness group.
 for(let turn=0;turn<2;turn++){
  const seen=new Set();
  for(const g of Q8){const V=U.slice();const idx=turn?(G+3)%4:G;
   V[idx]=turn?mul(V[idx],inv(g)):mul(g,V[idx]);seen.add(V.reduce(mul,one).join(','));
  }
  ck(seen.size===8);
 }
}
ck(2n*5n**4n<6n**4n);
console.log(tests+" exact periodic boundary, split-face and finite gauge-randomization checks");