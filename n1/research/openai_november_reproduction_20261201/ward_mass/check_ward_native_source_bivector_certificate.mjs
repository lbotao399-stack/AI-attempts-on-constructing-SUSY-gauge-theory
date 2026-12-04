import assert from 'node:assert/strict';
const mat=(m,n,f)=>Array.from({length:m},(_,i)=>Array.from({length:n},(_,j)=>f(i,j)));
const sum=(a)=>a.reduce((x,y)=>x+y,0n);
const tr=(A)=>mat(A[0].length,A.length,(i,j)=>A[j][i]);
const mm=(A,B)=>mat(A.length,B[0].length,(i,j)=>sum(A[i].map((x,k)=>x*B[k][j])));
const a=(A,B)=>mat(A.length,A[0].length,(i,j)=>A[i][j]+B[i][j]);
const s=(A,B)=>mat(A.length,A[0].length,(i,j)=>A[i][j]-B[i][j]);
const scl=(A,c)=>A.map(row=>row.map(x=>x*c));
const IP=(A,B)=>sum(A.map((row,i)=>sum(row.map((x,j)=>x*B[i][j]))));
const skew=(n,f)=>{const A=mat(n,n,(i,j)=>i<j?f(i,j):0n);return mat(n,n,(i,j)=>i<=j?A[i][j]:-A[j][i]);};
const minor=(A,i,j)=>A.filter((_,k)=>k!==i&&k!==j).map(r=>r.filter((_,k)=>k!==i&&k!==j));
function pf(A){if(!A.length)return 1n;let n=0n;for(let j=1;j<A.length;j++)n+=(-1n)**BigInt(j+1)*A[0][j]*pf(minor(A,0,j));return n;}
const cof=(A)=>skew(A.length,(i,j)=>(-1n)**BigInt(i+j)*pf(minor(A,i,j)));
let state=88n;
function r(){state=(1103515245n*state+12345n)%2147483648n;return (state>>9n)%17n-8n;}
let checks=0, singular=0, zeroWithNonzeroCof=0;
function eq(x,y){assert.deepStrictEqual(x,y);checks++;}
function ok(x){assert(x);checks++;}
for(let n of [2,4,6,8])for(let sample=0;sample<75;sample++){
 const M=skew(n,(i,j)=>sample%5===0&&j===n-1?0n:r());
 const P=cof(M),p=pf(M),I=mat(n,n,(i,j)=>i===j?1n:0n);eq(mm(M,P),scl(I,p));
 if(!p){singular++;if(P.some(row=>row.some(x=>x!==0n)))zeroWithNonzeroCof++;}
 const R=mat(n,5,r),X=mat(n,5,r),H=skew(5,r);
 const E=s(R,mm(M,X)),G=mm(tr(E),E),Z=mm(mm(E,H),tr(E));
 const K=a(s(mm(tr(R),X),mm(tr(X),R)),mm(mm(tr(X),M),X));
 eq(IP(H,mm(mm(tr(R),P),R)),p*IP(H,K)+IP(Z,P));
 eq(IP(Z,Z),IP(H,mm(mm(G,H),G)));
 const v=mat(n,1,r),row=mat(1,5,r),Er=mm(v,row);
 eq(mm(mm(Er,H),tr(Er)),mat(n,n,()=>0n));
 const u=mat(n,1,r),z=mat(n,1,r);const t=IP(u,u)*IP(z,z)-IP(u,z)**2n;
 const J=s(mm(u,tr(z)),mm(z,tr(u)));eq(IP(J,J),2n*t);ok(t>=0n);
}
ok(singular>20&&zeroWithNonzeroCof>20);
for(let k of [2,4,6])for(let trial=0;trial<55;trial++){
 const A=[[0n,1n],[-1n,0n]], Ai=scl(A,-1n),B=mat(2,k,r);
 const S=skew(k,(i,j)=>trial%3===0&&j===k-1?0n:r());
 const D=s(S,mm(mm(tr(B),Ai),B)), M=A.map((row,i)=>[...row,...B[i]]).concat(D.map((row,i)=>[...tr(B)[i].map(x=>-x),...row]));
 eq(pf(M),pf(S));
 const R=mat(k+2,4,r), Ra=R.slice(0,2), Rd=a(R.slice(2),mm(mm(tr(B),Ai),Ra));
 const H=skew(4,r);
 eq(IP(H,mm(mm(tr(R),cof(M)),R)),pf(S)*IP(H,mm(mm(tr(Ra),Ai),Ra))+IP(H,mm(mm(tr(Rd),cof(S)),Rd)));
}
for(let j=1n;j<=150n;j++){
 // Residual columns have large common component but true skew area j,
 // and it vanishes if their only extent is the common mode.
 const u=[[j],[0n],[0n]],v=[[j],[1n],[0n]], J=s(mm(u,tr(v)),mm(v,tr(u)));
 eq(IP(J,J),2n*j*j);
 ok(4n*j*j<4n*IP(u,u)*IP(v,v));
 const H=[[0n,1n],[-1n,0n]],E=[[j,j],[0n,0n],[0n,0n]];
 eq(mm(mm(E,H),tr(E)),mat(3,3,()=>0n));
}
console.log({exactChecks:checks,singular,zeroWithNonzeroCof});
