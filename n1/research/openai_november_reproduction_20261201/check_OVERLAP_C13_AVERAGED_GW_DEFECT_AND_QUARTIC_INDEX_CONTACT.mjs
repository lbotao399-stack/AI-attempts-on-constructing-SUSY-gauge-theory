
"use strict";
const gcd=(a,b)=>b===0n?(a<0n?-a:a):gcd(b,a%b);
const F=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(!b)throw Error("zero divisor");const g=gcd(a,b)*(b<0n?-1n:1n);return [a/g,b/g]};
const add=(a,b)=>F(a[0]*b[1]+a[1]*b[0],a[1]*b[1]),neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>F(a[0]*b[0],a[1]*b[1]),
  div=(a,b)=>F(a[0]*b[1],a[1]*b[0]),eq=(a,b)=>a[0]===b[0]&&a[1]===b[1];
const I=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>F(i===j?1:0)));
const A=(a,b)=>a.map((r,i)=>r.map((v,j)=>add(v,b[i][j]))),S=(a,b)=>a.map((r,i)=>r.map((v,j)=>sub(v,b[i][j]))),K=(a,s)=>a.map(r=>r.map(x=>mul(x,s)));
const T=a=>a[0].map((_,j)=>a.map(r=>r[j])),P=(a,b)=>a.map(r=>b[0].map((_,j)=>r.reduce((sum,x,k)=>add(sum,mul(x,b[k][j])),F(0))));
const E=(a,b)=>a.every((r,i)=>r.every((v,j)=>eq(v,b[i][j])));
const ac=(a,b)=>A(P(a,b),P(b,a));
function inverse(M){
 const n=M.length,B=M.map((r,i)=>r.concat(I(n)[i]));
 for(let i=0;i<n;i++){
  let j=i;while(j<n&&B[j][i][0]===0n)j++;
  if(j===n)throw Error("bad fixture singular lift");
  [B[j],B[i]]=[B[i],B[j]];
  const d=B[i][i];B[i]=B[i].map(v=>div(v,d));
  for(let k=0;k<n;k++)if(k!==i){const h=B[k][i];B[k]=B[k].map((v,t)=>sub(v,mul(h,B[i][t])))}
 }
 return B.map(r=>r.slice(n))
}

const n=4,N=16,Z=()=>Array.from({length:N},()=>F(0)),One=()=>{let x=Z();x[0]=F(1);return x};
const plus=(a,b)=>a.map((x,i)=>add(x,b[i])), minus=(a,b)=>a.map((x,i)=>sub(x,b[i])), scl=(a,s)=>a.map(x=>mul(x,s));
const bit=(a,j)=>(a>>j)&1,pc=a=>{let n=0;while(a){n++;a&=a-1}return n};
function times(a,b){
 const c=Z();for(let i=0;i<N;i++)for(let j=0;j<N;j++)if(!(i&j)){
   let parity=0;for(let k=0;k<n;k++)if(bit(i,k))parity^=pc(j&((1<<k)-1))&1;
   c[i|j]=add(c[i|j],mul(F(parity?-1:1),mul(a[i],b[j])));
 }
 return c;
}
const eqp=(a,b)=>a.every((x,i)=>eq(x,b[i]));
const varr=i=>{let x=Z();x[1<<i]=F(1);return x};
const Dp=(p,i)=>{let q=Z();for(let j=0;j<N;j++)if(bit(j,i))q[j^(1<<i)]=mul(p[j],F(pc(j&((1<<i)-1))%2?-1:1));return q};
const tr=a=>a.reduce((s,r,i)=>add(s,r[i]),F(0));
const Sum=a=>a.reduce(plus,Z());
const q=A=>{const a=Z();for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)a[(1<<i)|(1<<j)]=A[i][j];return a};
const ex=q=>plus(One(),plus(q,scl(times(q,q),F(1,2))));
const getv=G=>G.map(row=>Sum(row.map((a,j)=>scl(varr(j),a))));
const gamma=[[1,0,0,0],[0,1,0,0],[0,0,-1,0],[0,0,0,-1]].map(r=>r.map(v=>F(v)));
const C=[[0,1,0,0],[-1,0,0,0],[0,0,0,1],[0,0,-1,0]].map(r=>r.map(v=>F(v)));
const r=F(4,3),c=F(2,3),J=P(gamma,inverse(C));
function Vrot(t){
 const a=F(25-t*t,25+t*t),b=F(10*t,25+t*t),z=F(0),m=neg(b);
 return [[a,z,b,z],[z,a,z,m],[m,z,a,z],[z,b,z,a]];
}
let checks=0;const ck=(x,msg)=>{if(!x)throw Error(msg+" "+checks);checks++};
for(let a=-3;a<=3;a++)for(let b=-3;b<=3;b++){
 const Di=[[1,0,0,0],[0,1,0,0],[0,0,-1,0],[0,0,0,-1]].map(r=>r.map(v=>F(v)));
 const vs=[Vrot(a),Vrot(b),Di]; const p=[F(2,9),F(4,9),F(1,3)];
 const ds=vs.map(v=>K(A(I(n),v),F(3,4))), As=ds.map(d=>P(C,d)),Gs=ds.map(d=>P(gamma,S(I(n),K(d,c))));
 const qs=As.map(q), es=qs.map(ex);
 for(let j=0;j<3;j++){
  ck(E(A(P(T(Gs[j]),As[j]),P(As[j],Gs[j])),I(n).map(r=>r.map(_=>F(0)))),"actual axial skew action invariant");
 }
 const meanM=ds.map((x,j)=>K(x,p[j])).reduce(A);
 const da=As.map((x,j)=>S(x,P(C,meanM)));
 const ed=ds.map(x=>S(x,meanM));
 const W=ed.map((x,k)=>K(P(T(x),x),p[k])).reduce(A);
 ck(E(A(meanM,T(meanM)),K(A(P(T(meanM),meanM),W),r)),"positive averaged GW variance defect");
 const rho=Sum(es.map((e,j)=>scl(e,p[j])));
 const rho0=minus(rho,One());
 const rhoinv=plus(minus(One(),rho0),times(rho0,rho0));
 ck(eqp(times(rho,rhoinv),One()),"normalized Grassmann inverse");
 const rhov=Array.from({length:n},(_,k)=>Sum(Gs.map((G,j)=>scl(times(es[j],getv(G)[k]),p[j]))));
 const rhonu=Sum(Gs.map((G,j)=>scl(es[j],mul(p[j],tr(G)))));
 ck(eqp(Sum(rhov.map((v,i)=>Dp(v,i))),rhonu),"full nonlinear axial divergence and sign");
 const Vbar=rhov.map(v=>times(rhoinv,v)), nu=times(rhoinv,rhonu);
 const dv=Sum(Vbar.map((v,i)=>Dp(v,i)));
 const cGW=q(K(P(P(C,gamma),W),mul(F(2),c)));
 for(let i=0;i<N;i++)if(pc(i)===2)ck(eq(sub(dv[i],nu[i]),cGW[i]),"exact degree-two source Ward repair");
 // Fully signed quartic tensor with repeated indices vanishing by exterior order.
 const qp=qs.map((q,j)=>scl(q,p[j])),qmean=Sum(qp);
 const quart=scl(minus(Sum(qs.map((q,j)=>scl(times(q,q),p[j]))),times(qmean,qmean)),F(1,2));
 const Eaja=da.map((A,k)=>K(P(P(A,J),A),p[k])).reduce(A);
 const tracecov=da.map((A,i)=>K(A,mul(p[i],tr(P(J,A))))).reduce(A);
 for(let a0=0;a0<n;a0++)for(let a1=0;a1<n;a1++){
  let S0=F(0);
  for(let b0=0;b0<n;b0++)for(let b1=0;b1<n;b1++){
   const w=[a0,b0,b1,a1];if(new Set(w).size!==4)continue;
   let parity=0;for(let i=0;i<4;i++)for(let j=0;j<i;j++)if(w[j]>w[i])parity^=1;
   S0=add(S0,mul(J[b0][b1],mul(F(parity?-1:1),quart[N-1])));
  }
  ck(eq(S0,sub(mul(F(2),Eaja[a0][a1]),tracecov[a0][a1])),"exact quartic and index covariance contraction");
 }
}
globalThis.axialChecks=checks;
console.log(globalThis.axialChecks);
