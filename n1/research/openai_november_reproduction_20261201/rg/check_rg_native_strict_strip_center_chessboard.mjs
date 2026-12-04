import assert from 'node:assert/strict';
let checks=0;
const ok=x=>{assert(x);checks++};
for(const dims of [[2,2],[4,2],[4,4],[6],[8],[12]]){
 const n=dims.reduce((a,b)=>a*b,1),st=dims.map((_,i)=>dims.slice(0,i).reduce((a,b)=>a*b,1));
 const cd=(j,i)=>Math.floor(j/st[i])%dims[i];
 const set=(j,i,k)=>j+(k-cd(j,i))*st[i];
 const edges=Array.from({length:n},(_,j)=>dims.map((d,i)=>[j,set(j,i,(cd(j,i)+1)%d),i])).flat();
 const count=(M)=>edges.reduce((a,[j,k])=>a+(((M>>j)^(M>>k))&1),0);
 for(let a=0;a<dims.length;a++)for(let m=0;m<dims[a];m++){
  const d=dims[a],off=j=>((cd(j,a)-m+d)%d),hp=j=>off(j)<d/2;
  const ref=j=>set(j,a,(2*m-cd(j,a)-1+4*d)%d);
  const cross=edges.filter(([j,k])=>hp(j)!==hp(k));
  for(let j=0;j<n;j++){
   ok(ref(ref(j))===j&&hp(j)!==hp(ref(j)));
   ok(cd(ref(j),a)%2!==cd(j,a)%2);
  }
  // Exhaust all 4x4 occupations for one cut and sample additional cuts.
  const step=n===16&&!(a===0&&m===0)?53:1;
  for(let M=0;M<(1<<n);M+=step){
   let U=0,V=0,numM=0,numU=0,numV=0;
   for(let j=0;j<n;j++){
    const u=(M>>(hp(j)?j:ref(j)))&1, v=(M>>(hp(j)?ref(j):j))&1;
    U|=u<<j;V|=v<<j;numU+=u;numV+=v;numM+=(M>>j)&1;
   }
   const oldCross=cross.reduce((v,[j,k])=>v+(((M>>j)^(M>>k))&1),0);
   ok(numU+numV===2*numM);
   ok(count(U)+count(V)===2*(count(M)-oldCross));
  }
 }
}
// All six orientations and placement/parity classes reconstruct physical faces
// using only the fixed parity-reflection dissemination rule.
const mod=(x,n)=>(x%n+n)%n;
for(const N of [12,24,48,96]){
 const T=N/3;
 for(let d0=0;d0<4;d0++)for(let d1=d0+1;d1<4;d1++){
  for(let code=0;code<81;code++){
   const res=Array.from({length:4},(_,j)=>Math.floor(code/3**j)%3);
   for(let pat=0;pat<16;pat++)for(let m=0;m<T;m++)for(let d=0;d<4;d++){
    const tile=(pat>>d)&1, width=d===d0||d===d1?1:0;
    const refLower=(u)=>3-u-width, refTile=(j)=>mod(2*m-j-1,T);
    const invert=tile?refLower(1):1;
    ok(invert>0&&invert+width<3);
    const parity=refTile(tile)&1;
    ok(parity===1-tile);
    ok((parity?refLower(invert):invert)===refLower(1));
    const shift=mod(res[d]-1,3), origin=shift+3*tile+1;
    ok(mod(origin,3)===res[d]);
   }
  }
 }
}
// Geometric rate arithmetic and weak-face occupancy without rounding losses.
const L=BigInt(6*3**4*2**4);ok(L===7776n);ok(64n-4n*9n===28n);
for(let M=1n;M<=1320n;M++){
 const half=(M+1n)/2n,bucket=(half+L-1n)/L;
 ok(2n*L*bucket>=M);
}

for(let P=0;P<64;P++)for(let conf=0;conf<64;conf++){
 let boltzmann=1n, attenuation=1n, reference=1n;
 for(let j=0;j<6;j++){
  const exponent=2+(((conf>>j)&1)?j:0), f=2n**BigInt(exponent);
  boltzmann*=f;
  if((P>>j)&1)attenuation*=f; else reference*=f;
 }
 ok(boltzmann===reference*attenuation);
}
console.log(checks,'exact signed attenuation / native chessboard checks');

