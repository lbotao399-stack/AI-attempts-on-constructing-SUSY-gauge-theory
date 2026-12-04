// Native AP contact-deficit identities and finite matrix clock/kernel replay.
import assert from 'node:assert/strict';
let count=0;
const ck=x=>{assert(x);count++}, p=(a,n)=>a**BigInt(n);
for(let N=4;N<=40;N++)for(let k=1;2*k<=N;k++)for(let a=1n;a<=9n;a++)for(let b=0n;b<=a;b++){
 const den=p(a,N)+p(b,N), num=p(a,N-k)*p(b,k)+p(a,k)*p(b,N-k);
 const def=den-num;
 ck(def===(p(a,k)-p(b,k))*(p(a,N-k)-p(b,N-k)));
 ck(0n<=def&&def<=den);
 ck(def*p(a,k)<=(p(a,k)-p(b,k))*den);
 // It is enough to use exp(-sg)<=1/7 for a rational stress of the 1/3 bound.
 if(7n*p(b,k)<=p(a,k))ck(3n*def>=den);
 if(b===0n)ck(def===den);
}
for(let N=6;N<=35;N++)for(let k=1;k<N;k++){
 const t=[5n,3n,1n,0n];
 const A=[[1n,2n,-1n,4n],[2n,5n,-4n,2n],[-1n,-4n,7n,-2n],[4n,2n,-2n,1n]];
 const B=[[2n,-3n,6n,-5n],[-3n,0n,4n,9n],[6n,4n,-1n,1n],[-5n,9n,1n,3n]];
 const weights=Array.from({length:4},(_,i)=>p(t[i],N));
 const dot=(f,g)=>A.reduce((s,row,i)=>s+row.reduce((v,_,j)=>v+f(i,j)*g(i,j),0n),0n);
 const mark=[A,B], v=mark.map(M=>M.map(row=>row.slice()));
 const C=Array.from({length:2},(_,a)=>[0,1].map(b=>dot((i,j)=>v[a][i][j]*v[b][i][j],(i,j)=>weights[j])));
 const P=Array.from({length:2},(_,a)=>[0,1].map(b=>dot((i,j)=>v[a][i][j]*v[b][i][j],(i,j)=>p(t[i],k)*p(t[j],N-k))));
 const D=Array.from({length:2},(_,a)=>[0,1].map(b=>dot((i,j)=>v[a][i][j]*v[b][i][j],(i,j)=>i===3?weights[j]:0n)));
 for(let a=0;a<2;a++)for(let b=0;b<2;b++){
  let q0=0n, qk=0n, ker=0n;
  for(let j=0;j<4;j++){
   q0+=weights[j]*[0,1,2].reduce((s,i)=>s+v[a][i][j]*v[b][i][j],0n);
   ker+=weights[j]*v[a][3][j]*v[b][3][j];
   for(let i=0;i<3;i++)qk+=i===j?weights[j]*v[a][i][j]*v[b][i][j]:p(t[i],k)*p(t[j],N-k)*v[a][i][j]*v[b][i][j];
  }
  ck(C[a][b]===q0+ker&&D[a][b]===ker&&P[a][b]===qk);
 }
 for(const M of [C,P,D])ck(M[0][0]>=0n&&M[1][1]>=0n&&M[0][0]*M[1][1]>=M[1][0]*M[0][1]);
}
console.log(count+' exact folded deficit and native thermal Gram checks');
