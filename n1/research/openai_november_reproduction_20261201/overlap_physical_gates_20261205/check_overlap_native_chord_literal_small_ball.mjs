const N=4, I=Array.from({length:N},(_,i)=>Array.from({length:N},(_,j)=>BigInt(i===j)));
const add=(A,B,s=1n)=>A.map((r,i)=>r.map((x,j)=>x+s*B[i][j]));
const T=A=>A[0].map((_,j)=>A.map(r=>r[j]));
const M=(A,B)=>A.map(r=>B[0].map((_,j)=>r.reduce((s,x,i)=>s+x*B[i][j],0n)));
const det=A=>A.length===1?A[0][0]:A[0].reduce((s,x,j)=>s+(j%2===0?x:-x)*det(A.slice(1).map(r=>r.filter((_,k)=>k!==j))),0n);
const pf=A=>A[0][1]*A[2][3]-A[0][2]*A[1][3]+A[0][3]*A[1][2];
const co=(A,i,j)=>{if(i===j)return 0n;if(i>j)return -co(A,j,i);const c=[0,1,2,3].filter(k=>k!==i&&k!==j);return ((i+j)%2===1?1n:-1n)*A[c[0]][c[1]]};
let n=0;const ok=x=>{if(!x)throw Error("exact fixture "+n);++n;};
for(let s=1n;s<=23n;s++)for(let h=0n;h<=23n;h++)for(let a=1n;a<=5n;a++){
 const F=I.map((r,i)=>r.map((_,j)=>(BigInt(i+2)*s-BigInt(j+2)**2n*h+a)%17n));
 const K=I.map((r,i)=>r.map((_,j)=>(BigInt(i+2)**2n*h+BigInt(j+2)*s-a)%17n));
 const X=add(M(T(F),F),add(K,T(K),-1n));
 const A=det(add(I,M(X,T(X)))),B=det(add(I,M(T(K),K)));
 ok(det(add(I,M(X,K)))**2n<=A*B);
 ok(A<=det(add(I,X))**2n);
 const Y=add(F,T(F),-1n);
 const u=I.map((_,i)=>BigInt(i+1)*a+h),v=I.map((_,i)=>BigInt(i)**2n*s-a);
 const U=u.map((x,i)=>u.map((y,j)=>x*v[j]-v[i]*y));
 let raw=0n;for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)raw+=co(Y,i,j)*U[i][j];
 ok(pf(add(Y,U))-pf(Y)===raw);
 ok(pf(add(Y,U,3n))-pf(Y)===3n*raw);
}
console.log(n+" exact raw skew-cofactor and rectangular Gram checks");
