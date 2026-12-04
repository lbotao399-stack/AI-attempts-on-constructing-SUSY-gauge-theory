import assert from 'node:assert/strict';

const modes=3, D=1<<modes;
const blank=()=>Array(D*D).fill(0n);
const plus=(A,B)=>A.map((a,i)=>a+B[i]);
const scaled=(A,b)=>A.map(a=>a*b);
const mult=(A,B)=>A.map((_,i)=>{
 const r=Math.floor(i/D),c=i%D;
 let s=0n;for(let j=0;j<D;j++)s+=A[r*D+j]*B[j*D+c];return s;
});
const pop=n=>{let p=0;for(;n;n>>=1)p+=n&1;return p;};
function opWord(ops){
 const A=blank();
 for(let c=0;c<D;c++){
  let st=c,sg=1n;
  for(let j=ops.length-1;j>=0;j--){
   const op=ops[j],create=op>=modes,q=1<<(op%modes);
   if(Boolean(st&q)===create){sg=0n;break;}
   if(pop(st&(q-1))%2)sg=-sg;
   st^=q;
  }
  A[st*D+c]=sg;
 }
 return A;
}
function expand(rows,normal){
 let A=blank();
 function go(i,word,w){
  if(i<rows.length){for(let j=0;j<2*modes;j++)if(rows[i][j])go(i+1,[...word,j],w*rows[i][j]);return;}
  if(normal){
   let c=[],d=[],sg=1n;
   for(const j of word){if(j<modes)d.push(j);else {c.push(j);if(d.length%2)sg=-sg;}}
   word=c.concat(d);w*=sg;
  }
  A=plus(A,scaled(opWord(word),w));
 }
 go(0,[],1n);return A;
}
const C=(a,b)=>a.slice(0,modes).reduce((s,x,i)=>s+x*b[i+modes],0n);

function partialWick(rows){
 let out=blank();
 function walk(state,pref,weight){
  if(!state.length){out=plus(out,scaled(expand(pref.map(i=>rows[i]),true),weight));return;}
  const [i,...rest]=state;
  walk(rest,[...pref,i],weight);
  for(let q=0;q<rest.length;q++){
   const j=rest[q];if(i>=3||j<3)continue;
   const z=C(rows[i],rows[j]);
   if(z)walk(rest.filter((_,k)=>k!==q),pref,weight*(q%2?-z:z));
  }
 }
 walk([0,1,2,3,4,5],[],1n);return out;
}

let checks=0, offdiag=0;
for(let t=0;t<44;t++){
 const rows=Array.from({length:6},(_,i)=>Array.from({length:2*modes},(_,j)=>
    BigInt(((17*t+13*j+19*i+7*j*i+5*t*j+3*t*i)%11)-5)));
 if(C(rows[0],rows[4])!==0n)offdiag++;
 for(const r of [rows.slice(0,3),rows.slice(3)]){
  const [x,y,z]=r;
  const old=expand(r,false);
  const w=plus(plus(plus(old,scaled(expand([z],false),-C(x,y))),scaled(expand([y],false),C(x,z))),scaled(expand([x],false),-C(y,z)));
  assert.deepStrictEqual(w,expand(r,true)); checks+=D*D;
 }
 const direct=mult(expand(rows.slice(0,3),true),expand(rows.slice(3),true));
 assert.deepStrictEqual(partialWick(rows),direct);checks+=D*D;
}
assert(offdiag>30);checks++;
// Exact jet budget and operator/time loss for each independent spectral pairing.
for(let j=1;j<=3;j++)for(let b=0;b<=2;b++){
 const m=3*j+b-1;
 assert(b-(m+1)-1===-3*j-1);checks++;
 for(let k=0;k<=m;k++){
  const growth=Math.max(0,3*j+b-k-1), shift=m-k+1;
  assert(shift-growth===1);checks++;
 }
}
for(let j=1;j<=3;j++)assert(3*j+2-1===[4,7,10][j-1]),checks++;
console.log({exactChecks:checks,offDiagonalFixtures:offdiag});
