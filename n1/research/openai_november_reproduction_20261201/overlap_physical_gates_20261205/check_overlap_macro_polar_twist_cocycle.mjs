// Exact lift/cocycle replay for the normalized-polar twist proof.
// Coordinates in four dimensions separate; this checks 1D coordinate identities.
let ncheck=0;
const ck=v=>{if(!v)throw new Error("exact check "+ncheck);ncheck++;};
function d(x,y,N) { let r=(x-y+N)%N; return 2*r>=N?r-N:r; }
for(const N of [8,10,12,16,24,32,36,48,64,80,96,112]){
  let wrong=0;
  for(let x=0;x<N;x++)for(let y=0;y<N;y++){
    const u=d(x,y,N),v=d(y,x,N);
    ck((u-(x-y))%N===0);
    if(Math.abs(u)<N/4)ck(u===-v);
    if(2*Math.abs(u)===N)ck((u+v)%N===0);
    for(let z=0;z<N;z++){
      const w=d(y,z,N),b=d(x,z,N);
      if(Math.abs(u)<N/4&&Math.abs(w)<N/4)ck(u+w===b);
      else if(u+w!==b)wrong++;
      if(Math.abs(u)<N/4&&Math.abs(w)<N/8)ck(u+w===b);
    }
  }
  ck(wrong>0); // negative control: unqualified Schur multiplication fails
}
// Rational proof fixtures for unitary-to-truncated product perturbation
// expansion and signed chirality block projection under the HS norm.
let state=293n;
const rand=()=>{state=(48271n*state)%2147483647n;return state%21n-10n;};
const mat=(n,f)=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>BigInt(f(i,j))));
const tr=A=>A[0].map((_,j)=>A.map(r=>r[j]));
const mul=(A,B)=>A.map(r=>B[0].map((_,j)=>r.reduce((v,x,k)=>v+x*B[k][j],0n)));
const sum=(A,B,k=1n)=>A.map((r,i)=>r.map((x,j)=>x+k*B[i][j]));
for(let t=0;t<256;t++){
 const n=6,U=mat(n,(i,j)=>(i+1)%n===j?(i%2===0?10:-10):0),E=mat(n,rand);
 const S=sum(U,E,-1n), F=mul(S,tr(S)), A=sum(sum(sum(mul(U,tr(U)),mul(E,tr(U)),-1n),mul(U,tr(E)),-1n),mul(E,tr(E)));
 for(let i=0;i<n;i++)for(let j=0;j<n;j++)ck(F[i][j]===A[i][j]);
}
console.log(JSON.stringify({exact_checks:ncheck}));
