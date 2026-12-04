import assert from "node:assert/strict";
const ps=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
const parity=p=>p.reduce((n,a,i)=>n+p.slice(i+1).filter(b=>b<a).length,0)%2?-1n:1n;
const rotations=[];
for(const p of ps)for(let b=0;b<8;b++){
 const a=p.map((_,i)=>b>>i&1?-1n:1n);if(a.reduce((x,y)=>x*y,1n)!==parity(p)) continue;
 rotations.push(p.map((j,i)=>p.map((_,k)=>j===k?a[i]:0n)));
}
const det3=M=>ps.reduce((v,p)=>v+parity(p)*p.reduce((w,j,i)=>w*M[i][j],1n),0n);
let t=0, singular=0;
for(const O of rotations)for(const R of rotations){
 assert.equal(det3(O.map((x,i)=>x.map((y,j)=>y-R[i][j]))),0n);t++;
}
const pf=A=>{
 if(!A.length)return 1n;
 let z=0n;for(let j=1;j<A.length;j++)z+=(j%2?1n:-1n)*A[0][j]*pf(A.filter((_,i)=>i!==0&&i!==j).map(r=>r.filter((_,i)=>i!==0&&i!==j)));return z;
};
const zero=(n)=>Array.from({length:n},()=>Array(n).fill(0n));
const put=(A,i,j,x)=>{A[i][j]=x;A[j][i]=-x};
for(let a=-5n;a<=5n;a++)for(let b=-5n;b<=5n;b++)for(let c=-3n;c<=3n;c++)for(const seam of [-1n,1n]){
 const A=zero(4), H=zero(6);put(A,0,1,1n);put(A,2,3,1n);
 for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)put(H,i,j,A[i][j]);
 const x=[a,0n,b,1n],y=[0n,1n,c,seam];
 const M=A.map((r,i)=>r.map((v,j)=>v+x[i]*y[j]-y[i]*x[j]));
 // H=[A,L;-L^t,-J2]. A^-1=-A, and exactly Pf(H)=-Pf(M).
 for(let i=0;i<4;i++){put(H,i,4,x[i]);put(H,i,5,y[i]);}
 put(H,4,5,-1n);
 const S=-1n-x.reduce((v,xi,i)=>v+xi*A[i].reduce((w,v,j)=>w+v*y[j],0n),0n);
 assert.equal(pf(H),-pf(M));assert.equal(pf(H),pf(A)*S);t+=2;
 if(pf(M)===0n)singular++;
}
assert.ok(singular>0);
console.log(t+" exact signed adjoint-rotation rank and skew-border comparisons including "+singular+" singular updates");
