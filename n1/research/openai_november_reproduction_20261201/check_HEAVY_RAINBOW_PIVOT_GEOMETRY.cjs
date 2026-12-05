const A=require('node:assert/strict');
const C=[[[0,1],[2,6],[3,11],[4,12],[5,7],[8,10],[9,13],[14,15]],[[0,2],[1,9],[3,7],[4,5],[6,14],[8,12],[10,11],[13,15]],[[0,4],[1,3],[2,10],[5,13],[6,7],[8,9],[11,15],[12,14]],[[0,8],[1,5],[2,3],[4,6],[7,15],[9,11],[10,14],[12,13]]];
const edge=(p,q)=>Math.min(p,q)*16+Math.max(p,q);
const colors=new Map(C.flatMap((set,c)=>set.map(([p,q])=>[edge(p,q),c])));
let orient=0, wraps=0, pair=0, graph=0, exact=0;
A(colors.size===32);
for(const N of [4,6,8]){
 const V=N**4, xyz=x=>Array.from({length:4},(_,i)=>Math.floor(x/N**i)%N), id=x=>x.reduce((u,v,j)=>u+v*N**j,0);
 const shift=(x,i,s)=>{let p=xyz(x);p[i]=(p[i]+s+N)%N;return id(p)};
 const parity=x=>xyz(x).reduce((u,v,j)=>u+(v%2)*2**j,0);
 function link(x,i,s){let q=shift(x,i,s),b=s>0?x:q;return {v:q, id:4*b+i,c:colors.get(edge(parity(x),parity(q)))}}
 const edges=new Set();
 for(let x=0;x<V;x++)for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)for(let a of [-1,1])for(let b of [-1,1]){
 const A1=link(x,i,a),B=link(A1.v,j,b),C1=link(B.v,i,-a),D=link(C1.v,j,-b); A(D.v===x);
 const col=[A1.c,B.c,C1.c,D.c].sort();A(col.join(",")==="0,1,2,3");orient++;
 if((a===1&&xyz(x)[i]===N-1)||(a===-1&&xyz(x)[i]===0)||(b===1&&xyz(x)[j]===N-1)||(b===-1&&xyz(x)[j]===0))wraps++;
 if(a===1&&b===1){
 const ix=[A1.id,B.id,C1.id,D.id].sort((u,v)=>u-v);for(let i0=0;i0<4;i0++)for(let j0=i0+1;j0<4;j0++){const t=ix[i0]+"/"+ix[j0];A(!edges.has(t));edges.add(t);pair++;}
 }
 }
 for(let cp=0;cp<4;cp++){
  const inside=x=>xyz(x).every(a=>a>=1&&a<N-1);
  const seen=new Set([0]),stack=[0];
  while(stack.length){let x=stack.pop();for(let i=0;i<4;i++)for(let a of [-1,1]){let s=link(x,i,a);if(s.c!==cp&&!inside(s.v)&&!seen.has(s.v)){seen.add(s.v);stack.push(s.v);}}}
  A(seen.size===V-(N-2)**4);graph+=seen.size;
  const all=new Set(seen), tail=[...seen];while(tail.length){let x=tail.pop();for(let i=0;i<4;i++)for(let a of [-1,1]){let s=link(x,i,a);if(s.c!==cp&&!all.has(s.v)){all.add(s.v);tail.push(s.v);}}}
  A(all.size===V);graph+=V;
  let retained=0;for(let x=0;x<V;x++)for(let i=0;i<4;i++){let z=link(x,i,1);if(z.c!==cp&&(inside(x)||inside(z.v)))retained++;}
  A(retained>=3*(N-2)**4);exact++;
 }
}
let odd=0,hitchecks=0;
for(const N of [5,7]){
 const V=N**4,M=N-2,xyz=x=>Array.from({length:4},(_,i)=>Math.floor(x/N**i)%N), id=x=>x.reduce((u,v,j)=>u+v*N**j,0);
 const mod=x=>(x%N+N)%N;
 const sh=(x,i,k)=>{let p=xyz(x);p[i]=mod(p[i]+k);return id(p)};
 const pts=Array.from({length:V},(_,j)=>xyz(j));
 const S=Array.from({length:4},()=>new Set());
 for(let x=0;x<V;x++)for(let i=0;i<4;i++){
   const a=pts[x],b=pts[sh(x,i,1)];
   if(a.some(z=>z<1||z>=N-1)||b.some(z=>z<1||z>=N-1))continue;
   const p=a.reduce((u,x,m)=>u+(x%2)*2**m,0);
   S[colors.get(edge(p,p^(2**i)))].add(4*x+i);
 }
 for(let x=0;x<V;x++)for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)for(let c=0;c<4;c++){
  let face=[4*x+i,4*sh(x,i,1)+j,4*sh(x,j,1)+i,4*x+j];
  A(face.filter(e=>S[c].has(e)).length<=1);odd++;
 }
 for(let i=0;i<4;i++){
  let cnt=0;for(let c=0;c<4;c++)for(let x=0;x<V;x++)cnt+=S[c].has(4*x+i)?1:0;
  A(cnt===(M-1)*M**3);hitchecks++;
 }
}
console.log({orient,wraps,pair,graph,exact,odd,hitchecks});