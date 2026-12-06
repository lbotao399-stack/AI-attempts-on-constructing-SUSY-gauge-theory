// Replays the noncommuting static AP factor and exact shell upper estimates.
const mat=(n,fn)=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>fn(i,j)));
const add=(a,b)=>mat(a.length,(i,j)=>a[i][j]+b[i][j]);
const sub=(a,b)=>mat(a.length,(i,j)=>a[i][j]-b[i][j]);
const scale=(a,b)=>mat(a.length,(i,j)=>a[i][j]*b);
const mul=(a,b)=>mat(a.length,(i,j)=>a[i].reduce((s,x,k)=>s+x*b[k][j],0n));
const tr=a=>mat(a.length,(i,j)=>a[j][i]);
const eq=(a,b)=>a.every((row,i)=>row.every((x,j)=>x===b[i][j]));
const n=6,I=mat(n,(i,j)=>i===j?1n:0n),O=scale(I,0n),g=mat(n,(i,j)=>i!==j?0n:i<3?1n:-1n);
let count=0, nonComm=0;
for(let f=0;f<80;f++){
 const r=(i,j)=>BigInt((11*f+7*i+13*j+3*i*j)%19-9);
 const B=mat(n,(i,j)=>(i<3)===(j<3)?r(Math.min(i,j),Math.max(i,j)):0n);
 const K=mat(n,(i,j)=>(i<3)===(j<3)?0n:i<3?r(i,j):-r(j,i));
 if(!eq(mul(B,K),mul(K,B)))nonComm++;
 const s=BigInt(f%19-9);
 const Xr=add(B,K),Xi=scale(g,s),A=mul(g,Xr);
 const T=add(mul(A,A),scale(I,s*s));
 if(!eq(tr(A),A))throw Error("A non-Hermitian");
 if(!eq(add(mul(tr(Xr),Xr),mul(tr(Xi),Xi)),T))throw Error("real X*X");
 if(!eq(sub(mul(tr(Xr),Xi),mul(tr(Xi),Xr)),O))throw Error("imag X*X");
 if(!eq(mul(A,T),mul(T,A)))throw Error("functional calculus");
 if(!eq(mul(g,mul(Xi,T)),scale(T,s)))throw Error("definite multiplier identity");
 count+=5;
}
if(nonComm<70)throw Error("commuting fixtures");
for(const N of [5,6,9,12,16,24,32,47,64,95,128,512,1024]) {
 const sp=Array.from({length:N},(_,i)=>Math.min(2*i,2*(N-i)));
 const tm=Array.from({length:N},(_,i)=>Math.min(2*i+1,2*N-(2*i+1)));
 const box=r=>BigInt(sp.filter(x=>x<=r).length)**3n*BigInt(tm.filter(x=>x<=r).length);
 const S=Math.ceil(Math.log2(N)); const den=4n**BigInt(S);
 let shell=box(1)*den;
 for(let j=1;j<=S;j++){
   let k=2**j,prev=2**(j-1);const c=box(k)-box(prev);
   if(c<0n||c>BigInt(2*k+1)**4n)throw Error("count");
   shell+=c*(den/4n**BigInt(j-1)); count++;
 }
 if(shell*BigInt(N)**2n>5000n*BigInt(N)**4n*den)throw Error("uniform normalized inverse-square sum");
 count++;
}
console.log(`${count} exact assertions; ${nonComm} genuinely noncommuting Wilson-block fixtures.`);
