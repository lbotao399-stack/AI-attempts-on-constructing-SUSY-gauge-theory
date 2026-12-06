// Exact integer checks for projected sheet packing and dyadic Schur powers.
// These do not numerically evaluate the four-dimensional overlap.
let checks=0;const ck=(b)=>{if(!b)throw Error("check "+checks);checks++};
const dist=(a,b,N)=>Math.min(Math.abs(a-b),N-Math.abs(a-b));
for(const N of [8,12,16,20,24,32,48,64,96]){
 for(let w=1;w<=N/8;w++)for(let R=1;R<=N/2;R++){
   const B=Math.min(N,2*R+1), C=Math.min(N,2*w+1);
   const inter=Array.from({length:N},(_,t)=>{
     let n=0;for(let h=0;h<N;h++)if(dist(h,0,N)<=w&&dist(h,t,N)<=R)n++;
     return n;
   });
   for(let i=0;i<N;i++)for(let j=0;j<N;j++){
     const count=B*B*inter[i]*inter[j];
     ck(count<=B**4&&count<=B*B*C*C);
   }
 }
}
for(let k=3;k<=26;k++){
 const N=2**k;
 for(let m=0;m<=k-3;m++){
  const W=2**m,out1=[],out2=[];
  for(let j=0;j<=k;j++){
    const R=2**j,V=Math.min(R**4,W**2*R**2);
    // First Schur sum scaled by N; second is already integral.
    out1.push(BigInt(V)*BigInt(N)/BigInt(R)**3n);
    out2.push(BigInt(V)/BigInt(R)**2n);
  }
  ck(out1.reduce((a,b)=>a+b,0n)<=3n*BigInt(W)*BigInt(N));
  ck(out2.reduce((a,b)=>a+b,0n)<=BigInt(k-m+2)*BigInt(W)**2n);
 }
}
// Test exact weighted resolvent/Schur inverse identity on many noncommuting
// finite sparse weights, using a prime-field replay independent of the packing.
const p=101n,n=4,M=x=>((x%p)+p)%p;
const I=()=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>BigInt(i===j)));
const mul=(a,b)=>a.map((row,i)=>row.map((_,j)=>M(row.reduce((s,x,k)=>s+x*b[k][j],0n))));
const add=(a,b,s=1n)=>a.map((r,i)=>r.map((v,j)=>M(v+s*b[i][j])));
function pow(b,k){let v=1n;while(k){if(k%2n)v=M(v*b);b=M(b*b);k/=2n;}return v;}
function inv(a){const id=I(),A=a.map((r,i)=>[...r,...id[i]]);
 for(let j=0;j<n;j++){
   let i=j;while(i<n&&!A[i][j])i++;if(i===n)return null;
   [A[i],A[j]]=[A[j],A[i]];const iv=pow(A[j][j],p-2n);A[j]=A[j].map(x=>M(x*iv));
   for(let i=0;i<n;i++)if(i!==j){const f=A[i][j]; A[i]=A[i].map((x,k)=>M(x-f*A[j][k]));}
 }return A.map(r=>r.slice(n));}
for(let seed=0;seed<320;seed++){
 const A=I().map((r,i)=>r.map((a,j)=>M(a+BigInt((seed*13*(i+1)*(j+2)+7*i*i*j+seed*i*j*j+3*j)%91))));
 const L=I().map((r,i)=>r.map((_,j)=>M(BigInt((seed*11*(j+3)+7*i*i*j+(seed%9)*j*j*i+3*j)%93))));
 const J=I().map((r,i)=>r.map((a,j)=>a*BigInt(1+(seed+2*i)%19)));
 const G=inv(A);if(!G)continue;
 const R=inv(add(I(),mul(mul(mul(L,J),G),J)));if(!R)continue;
 const D=add(A,mul(mul(J,L),J)),W=add(G,mul(mul(mul(mul(mul(G,J),R),L),J),G),-1n),P=mul(D,W),Q=mul(W,D);
 for(let i=0;i<n;i++)for(let j=0;j<n;j++)ck(P[i][j]===BigInt(i===j)&&Q[i][j]===BigInt(i===j));
}
console.log(checks+" exact periodic projection, dyadic Schur and Woodbury checks");