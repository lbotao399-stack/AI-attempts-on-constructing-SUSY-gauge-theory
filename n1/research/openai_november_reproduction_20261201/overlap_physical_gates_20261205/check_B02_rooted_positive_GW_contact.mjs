// Exact finite field fixtures of the noncommuting positive-contact identity.
const p=1009,m=x=>((x%p)+p)%p,iv=x=>{if(!m(x))throw Error('zero divisor');let a=1,b=m(x);for(let k=p-2;k;k>>=1,b=m(b*b))if(k&1)a=m(a*b);return a;};
const I=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>+(i===j)));
const T=A=>A[0].map((_,i)=>A.map(r=>r[i]));
const M=(A,B)=>A.map(r=>T(B).map(q=>m(r.reduce((a,x,j)=>a+x*q[j],0))));
const add=(A,B,s=1)=>A.map((r,i)=>r.map((x,j)=>m(x+s*B[i][j])));
const inv=A=>{let n=A.length,B=A.map((r,i)=>r.concat(I(n)[i]));for(let i=0;i<n;i++){
 let k=B.findIndex((r,j)=>j>=i&&r[i]);if(k<0)return null;
 [B[i],B[k]]=[B[k],B[i]];
 let c=iv(B[i][i]);B[i]=B[i].map(x=>m(c*x));
 for(let j=0;j<n;j++)if(j!==i){let c=B[j][i];B[j]=B[j].map((x,l)=>m(x-c*B[i][l]));}
 }return B.map(r=>r.slice(n));};
let n=0;
const eq=(A,B)=>{for(let i=0;i<A.length;i++)for(let j=0;j<A.length;j++){if(A[i][j]!==B[i][j])throw Error([n,i,j]);n++;}};
for(let a=2;a<=22;a++)for(let b=2;b<=27;b++){
 const D=I(4);for(let k=0;k<2;k++){
 let u=(k?a:b),j=2*k,c=iv(1+u*u),x=m(2*u*c),y=m((1-u*u)*c),s=m(x*x),t=m(x*y);
 D[j][j]=D[j+1][j+1]=s;D[j][j+1]=t;D[j+1][j]=m(-t);
 }
 const W0=Array.from({length:4},(_,i)=>Array.from({length:4},(_,j)=>m(a*i*i+b*j*j+(i+1)*(j+5)*(a+b))));
 const W=M(T(W0),W0), R=inv(add(I(4),W)), A=add(D,W), B=add(I(4),D,-1);
 if(!R)continue;
 const H=add(A,T(A)).map(r=>r.map(x=>m(x*iv(2))));
 eq(add(H,M(M(T(A),R),A),-1),M(M(M(T(B),W),R),B));
 const X=inv(A);if(!X)continue;
 const Y=add(X,T(X)).map(r=>r.map(x=>m(x*iv(2))));
 eq(add(Y,R,-1),M(M(M(M(M(T(X),T(B)),W),R),B),X));
}
console.log(n+" exact noncommuting GW contact/positive response entries");