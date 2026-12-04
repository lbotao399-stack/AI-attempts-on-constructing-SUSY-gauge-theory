const q=(a,b=1n)=>[BigInt(a),BigInt(b)], add=([a,b],[c,d])=>q(a*d+b*c,b*d), neg=([a,b])=>q(-a,b), sub=(a,b)=>add(a,neg(b)), mul=([a,b],[c,d])=>q(a*c,b*d), eq=([a,b],[c,d])=>a*d===b*c, ge=([a,b],[c,d])=>a*d>=b*c, sq=a=>mul(a,a), div=([a,b],[c,d])=>q(a*d,b*c);
const one=q(1),val=(t,s)=>add(s,mul(sq(t),sub(one,s)));
let checks=0;
for(let a=1n;a<=32n;a++)for(let b=1n;b<=32n;b++){
 const re=q(a*a,a*a+b*b), im=q(a*b,a*a+b*b), s=add(sq(re),sq(im)), t1=q(1,3),t2=q(2,3);
 if(!eq(re,s))throw Error("defect circle");
 for(const t of [t1,t2]) {
 const pp=add(sq(add(t,mul(sub(one,t),re))),sq(mul(sub(one,t),im)));
 if(!eq(pp,val(t,s)))throw Error("regulator modulus");
 checks++;
 }
 const rho2=add(s,mul(q(1,7),sub(one,s)));
 if(!ge(div(val(t2,s),val(t1,s)),div(val(t2,rho2),val(t1,rho2))))throw Error("finite-pressure factor");
 checks++;
}
console.log(checks+" exact defect-regulator and finite-pressure checks passed");
{
const P=1009n; const mod=x=>(x%P+P)%P;
function i(x){let t=1n;x=mod(x);for(let k=P-2n;k;k>>=1n,x=mod(x*x))if(k&1n)t=mod(t*x);return t;}
let seed=233;const rnd=()=>BigInt((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>13);
const inv2=i(2n);
const m=(n,p,f)=>Array.from({length:n},(_,j)=>Array.from({length:p},(_,k)=>mod(f(j,k))));
const mul=(A,B)=>m(A.length,B[0].length,(j,k)=>A[j].reduce((s,x,l)=>s+x*B[l][k],0n));
const T=A=>m(A[0].length,A.length,(j,k)=>A[k][j]);
const scale=(A,k)=>A.map(r=>r.map(x=>mod(k*x)));
const add=(A,B)=>m(A.length,A[0].length,(j,k)=>A[j][k]+B[j][k]);
const eq=(A,B)=>A.every((r,j)=>r.every((v,k)=>v===B[j][k]));
const E=n=>m(n,n,(j,k)=>j===k?1n:0n);
const cut=(A,R,C)=>R.map(a=>C.map(b=>A[a][b]));
let t=0;
for(let rep=0;rep<1024;rep++){
 const n=6; let U=E(n);
 for(let q=0;q<9;q++){
  const a=Number(rnd()%6n), b=(a+1+Number(rnd()%5n))%6, z=rnd()%23n, den=i(1n+z*z), c=mod((1n-z*z)*den), d=mod(2n*z*den);
  const R=E(n);R[a][a]=R[b][b]=c;R[a][b]=d;R[b][a]=mod(-d);U=mul(U,R);
 }
 const A=scale(add(E(n),U),inv2), theta=1n+rnd()%31n, alpha=1n-theta, F=add(scale(E(n),theta),scale(A,alpha)), C=mul(T(A),A);
 if(!eq(C,scale(add(A,T(A)),inv2)))throw Error("global dissipative");t++;
 if(!eq(mul(T(F),F),add(scale(E(n),theta*theta),scale(C,1n-theta*theta))))throw Error("global gram");t++;
 const J=[0,1,2],K=[3,4,5], M=cut(A,J,J), X=cut(A,K,J), Q=cut(F,J,J), D=mul(T(M),M), B=mul(T(X),X);
 if(!eq(scale(add(M,T(M)),inv2),add(D,B)))throw Error("principal dissipative");t++;
 if(!eq(mul(T(Q),Q),add(add(scale(E(3),theta*theta),scale(D,1n-theta*theta)),scale(B,2n*theta*alpha))))throw Error("principal gram");t++;
}
console.log(t+" exact regulator Gram checks");

}
