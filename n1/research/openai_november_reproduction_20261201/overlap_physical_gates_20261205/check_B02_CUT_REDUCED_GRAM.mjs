// Exact finite-field coefficient replay; algebra fixture, not gauge sampling.
const p=1009, m=x=>((x%p)+p)%p, inv=x=>{if(!m(x))throw Error("zero divisor");let b=m(x),a=1;for(let j=p-2;j;j>>=1,b=m(b*b))if(j&1)a=m(a*b);return a;};
const T=A=>A[0].map((_,j)=>A.map(r=>r[j])), M=(A,B)=>A.map(r=>T(B).map(q=>m(r.reduce((z,x,i)=>z+x*q[i],0))));
const diag=a=>a.map((x,i)=>a.map((_,j)=>i===j?x:0));
const d=A=>{const U=A.map(r=>r.slice());let z=1;for(let i=0;i<U.length;i++){let k=U.findIndex((r,j)=>j>=i&&r[i]);if(k<0)return 0;if(k!==i){[U[k],U[i]]=[U[i],U[k]];z=m(-z);}const a=U[i][i];z=m(z*a);for(let j=i+1;j<U.length;j++){let b=m(U[j][i]*inv(a));for(let k=i;k<U.length;k++)U[j][k]=m(U[j][k]-b*U[i][k]);}}return z;};
const addI=(A,t)=>A.map((r,i)=>r.map((x,j)=>i===j?m(x+t):x));
const coeff=(ys,k)=>{let z=0;for(let i=0;i<ys.length;i++){let Q=[1],den=1;for(let j=0;j<ys.length;j++)if(j!==i){let R=Array(Q.length+1).fill(0);for(let h=0;h<Q.length;h++){R[h]=m(R[h]-j*Q[h]);R[h+1]=m(R[h+1]+Q[h]);}Q=R;den=m(den*(i-j));}z=m(z+ys[i]*Q[k]*inv(den));}return z;};
const rot=(Q,i,j,r)=>{let a=inv(1+r*r),c=m((1-r*r)*a),s=m(2*r*a);for(const row of Q){let x=row[i],y=row[j];row[i]=m(c*x+s*y);row[j]=m(-s*x+c*y);}return Q;};
const I=()=>diag(Array(8).fill(1));
let n=0, nonzero=0;
const eq=(a,b)=>{if(m(a-b))throw Error([n,a,b]);n++;};
for(let i=1;i<=20;i++)for(let j=1;j<=21;j++){
 const q=rot(rot(rot(rot(I(),0,5,i),1,4,j),3,7,i+j),2,6,i+2*j);
 const z=q.map(r=>r.slice(0,4)), b=diag(Array.from({length:8},(_,k)=>m(1+i+j*(k+1)+2*k)));
 if(b.some((r,k)=>!r[k]))continue;
 const D=diag(b.map((r,k)=>inv(m(r[k]*r[k])))), U=M(M(b,D),b);
 eq(d(U),1);
 const pos=[1+i,2+j,3+i+j,4+i+2*j], out=M(M(q,diag([0,0,0,0,...pos])),T(q)), outB=M(M(b,out),b);
 const c=coeff(Array.from({length:9},(_,t)=>d(addI(outB,t))),4);
 const f=pos.reduce((a,x)=>m(a*x),1), G=M(M(T(z),D),z), g=d(G);
 eq(m(c*d(D)),m(f*g));
 for(let a=0;a<4;a++){
  const proj=diag(Array.from({length:8},(_,k)=>((k+a)%8)<5?1:0));
  const mark=d(M(M(T(z),proj),z));if(mark&&g)nonzero++;
  eq(m(c*d(D)*mark),m(f*g*mark));
 }
}
if(nonzero<100||n<2200)throw Error({nonzero,n});
console.log(n+" exact modular determinant/Gram checks, "+nonzero+" nonzero oriented-volume fixtures");
