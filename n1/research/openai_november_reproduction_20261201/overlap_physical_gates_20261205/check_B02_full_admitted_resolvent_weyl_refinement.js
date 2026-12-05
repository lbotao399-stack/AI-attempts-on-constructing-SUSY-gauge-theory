// Standalone exact audit controls for full-resolvent Weyl refinement.
// These check algebra and AP halo locality geometry, not a physical theorem.
const ok=(v,m)=>{if(!v)throw Error(m);};
const zz=(a=0,b=0)=>[BigInt(a),BigInt(b)],add=(x,y)=>[x[0]+y[0],x[1]+y[1]],
 neg=x=>[-x[0],-x[1]],sub=(x,y)=>add(x,neg(y)),mul=(x,y)=>[x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0]];
const mm=(A,B)=>A.map((r,i)=>r.map((_,j)=>r.reduce((v,a,k)=>add(v,mul(a,B[k][j])),zz())));
const adj=A=>[[A[1][1],neg(A[0][1])],[neg(A[1][0]),A[0][0]]];
const det=A=>sub(mul(A[0][0],A[1][1]),mul(A[0][1],A[1][0]));
const ga=(H,t)=>H.map((r,i)=>r.map((x,j)=>zz(x,i===j?-t:0)));
let identities=0;
for(let u=-2;u<=2;u++)for(let t=0;t<=4;t++){
  let A=ga([[1,u],[u,-1]],t),B=ga([[2,1],[1,-2]],t);
  let da=det(A),db=det(B),J=adj(A),K=adj(B);
  const C=A.map((r,i)=>r.map((x,j)=>sub(B[i][j],x)));
  const R=mm(mm(J,C),K);
  for(let i=0;i<2;i++)for(let j=0;j<2;j++){
    const L=sub(mul(J[i][j],db),mul(K[i][j],da));
    ok(L[0]===R[i][j][0]&&L[1]===R[i][j][1],"actual/free resolvent subtraction sign");
  }
  identities++;
}
function walk(N,y,depth){const o=N/2;let v=Array(N).fill(0n);v[o+y]=1n;
 const table=[v];for(let k=0;k<depth;k++){
  const w=Array(N).fill(0n);for(let i=0;i<N;i++){
   w[i]+=v[i];w[(i+1)%N]+=(i===N-1?-1n:1n)*v[i];
   w[(i+N-1)%N]+=(i===0?-1n:1n)*v[i];
  }table.push(w);v=w;
 }return table;
}
let halos=0,spills=0;
for(let L=1;L<=4;L++)for(let w=1;w<=5;w++){
 const N=128,n=2*(L+2*w+2);
 for(let y=-L;y<=L;y++){
  const A=walk(N,y,w+1),B=walk(n,y,w+1);
  for(let k=0;k<=w;k++){
   for(let x=-(L+w);x<=L+w;x++){ok(A[k][N/2+x]===B[k][n/2+x],"free AP halo polynomial");halos++;}
   for(let x=0;x<N;x++)if(Math.abs(x-N/2)>L+w){ok(A[k][x]===0n,"output spill before halo width");spills++;}
  }
 }
}
console.log("exact resolvent identities, free AP halo entries, pre-halo output-spill zeros",identities,halos,spills);
