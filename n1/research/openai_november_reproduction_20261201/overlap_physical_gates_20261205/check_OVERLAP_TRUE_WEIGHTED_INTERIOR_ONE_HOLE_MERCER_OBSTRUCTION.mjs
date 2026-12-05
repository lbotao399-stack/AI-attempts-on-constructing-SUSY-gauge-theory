function exact(N,i,depth=24){
let h=N/2,n=2*N,Id=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>BigInt(i===j))),O=Id.map(r=>r.map(()=>0n));
const den=1000000n*1000001n*1000004n,D=den**2n;
const m=(A,B)=>{let C=O.map(r=>r.slice());for(let i=0;i<n;i++)for(let k=0;k<n;k++)if(A[i][k])for(let j=0;j<n;j++)if(B[k][j])C[i][j]+=A[i][k]*B[k][j];return C},t=A=>A[0].map((_,j)=>A.map(r=>r[j]));
function pol(A,B){
let X=O.map(r=>r.slice());
for(let j=0;j<N;j++){let f=(j+1)%N,b=(j+N-1)%N,k=j===i?A:j===N-1-i?B:1n,d=1000000n+k*k;if(den%d)throw Error("den");let a=den/d*2n*k*k,s=den/d*2000n*k;X[2*j][2*b]=j===h?den:-den;X[2*j+1][2*f+1]=j===h-1?den:-den;X[2*j][2*j]=X[2*j+1][2*j+1]=a;X[2*j][2*j+1]=s;X[2*j+1][2*j]=-s;}
let E=m(t(X),X);for(let j=0;j<n;j++){E[j][j]-=D;if(20n*E[j].reduce((s,x)=>s+(x<0n?-x:x),0n)>=D)throw Error("norm");}
let P=Id, val=-X[2*N-1][1],choose=1n;
for(let j=1n;j<=depth;j++){P=m(P,E);choose=choose*(4n*j-2n)/j;let entry=X[2*N-1].reduce((s,x,k)=>s+x*P[k][1],0n);val=val*(4n*D)+(j%2n?1n:-1n)*choose*entry;}
return val;
}
let aa=pol(2n,2n),bb=pol(0n,0n),ab=pol(2n,0n),ba=pol(0n,2n), Q=den*(4n*D)**BigInt(depth), delta=aa*bb-ab*ba;
if(ab!==ba)throw Error("reflection");
if(!(5249n*Q*Q < -delta*10n**32n && -delta*10n**32n < 5250n*Q*Q))throw Error("margin"); // actual approximate < -10^-25
if(8n*20n*10n**32n>=19n*4n*20n**BigInt(depth+1))throw Error("tail");
return ((-delta*10n**32n)/(Q*Q)).toString()+' e-32 (negative)';
}

const output=[6,8,12,36,72,108].map(n=>[n,exact(n,1)]);if(typeof console!=="undefined")console.log(output);output
