const P=1009, m=x=>((x%P)+P)%P;
const inv=x=>{if(!m(x))throw Error("zero");let y=1,z=m(x);for(let i=P-2;i;i>>=1,z=m(z*z))if(i&1)y=m(y*z);return y;};
const mat=(n,f)=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>m(f(i,j))));const T=A=>A[0].map((_,j)=>A.map(r=>r[j]));
const mul=(A,B)=>{const C=T(B);return A.map(r=>C.map(c=>m(r.reduce((s,x,j)=>s+x*c[j],0))));};
const pof=A=>{if(!A.length)return 1;const a=A.map(r=>r.slice());let y=1;for(let j=0;j<a.length;j+=2){const u=a[j].findIndex((x,k)=>k>j&&x!==0);if(u<0)return 0;if(u!==j+1){[a[u],a[j+1]]=[a[j+1],a[u]];for(const r of a)[r[u],r[j+1]]=[r[j+1],r[u]];y=m(-y);}const q=a[j][j+1],t=inv(q);y=m(y*q);for(let k=j+2;k<a.length;k++)for(let l=k+1;l<a.length;l++){a[k][l]=m(a[k][l]+t*(a[j+1][k]*a[j][l]-a[j][k]*a[j+1][l]));a[l][k]=m(-a[k][l]);}}return y;};
const det=A=>{if(!A.length)return 1;const a=A.map(r=>r.slice());let y=1;for(let j=0;j<a.length;j++){const u=a.findIndex((r,k)=>k>=j&&r[j]!==0);if(u<0)return 0;if(u!==j){[a[u],a[j]]=[a[j],a[u]];y=m(-y);}const q=a[j][j],t=inv(q);y=m(y*q);for(let k=j+1;k<a.length;k++){const z=m(a[k][j]*t);for(let l=j;l<a.length;l++)a[k][l]=m(a[k][l]-z*a[j][l]);}}return y;};
const coeff=y=>{let c=y.map(()=>0);for(let i=0;i<y.length;i++){let q=[1],den=1;for(let j=0;j<y.length;j++)if(j!==i){const r=q.map(()=>0).concat(0);q.forEach((x,k)=>{r[k]=m(r[k]-j*x);r[k+1]=m(r[k+1]+x);});q=r;den=m(den*(i-j));}q.forEach((x,k)=>c[k]=m(c[k]+x*y[i]*inv(den)));}return c;};
const sub=(A,lo,hi)=>A.slice(lo,hi).map(r=>r.slice(lo,hi));
let s=117, count=0;const r=()=>s=m(87*s+11);
const check=(x,y)=>{if(m(x-y))throw Error(JSON.stringify({x,y,count}));count++;};
for(let b=2;b<=4;b++)for(let z=1;z<=b;z++)for(let a=0;a<=36;a++){
 const n=4*b,k=2*z;const g=i=>i%4<2?1:-1;
 const Gamma=mat(n,(i,j)=>i===j?g(i):0),J=mat(n,(i,j)=>j===(i^1)?(i%2?-1:1):0),C=mul(J,Gamma);
 const D=mat(n,(i,j)=>{let block=i>>2;if(block<z)return 0;let u=m(a+2*block+2),h=m(1+u*u);if(!h){u=2;h=5;}
 const c=m((1-u*u)*inv(h)),k=m(u*inv(h)),x=m((1+c)*inv(2));return i===j?x:j===(i^2)?k*g(i):0;});
 const V=Array.from({length:2*k},()=>Array.from({length:n},r));
 if(a%5===0)for(const v of V)v[0]=v[1]=v[2]=v[3]=0;
 const S=mul(T(V),V),Sj=mul(mul(J,S),T(J));
 const B=mat(n,(i,j)=>(S[i][j]+Sj[i][j])*(1+g(i)*g(j))*inv(4));
 const cb=mul(C,B),cd=mul(C,D);
 for(let i=0;i<n;i++)for(let j=0;j<n;j++){check(cb[i][j]+cb[j][i],0);check(cd[i][j]+cd[j][i],0);}
 const y=Array.from({length:1+n/2},(_,t)=>pof(mat(n,(i,j)=>cd[i][j]+t*cb[i][j])));
 const cv=coeff(y), d0=det(sub(B,0,2*k)), dp=det(sub(D,2*k,n));
 for(let i=0;i<k;i++)check(cv[i],0);
 check(cv[k]*cv[k],m(d0*dp));
 const s0=det(sub(S,0,2*k)), v0=det(V.map(row=>row.slice(0,2*k)));
 check(s0,m(v0*v0));if(a%5===0)for(const x of cv)check(x,0);
}
console.log(count+" exact compatible Pf coefficient and singular-kernel checks");
