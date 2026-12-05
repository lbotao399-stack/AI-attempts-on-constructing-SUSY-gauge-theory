// Exact rational Gaussian-mixture, heat, and positive-variance replay.
let checks=0;
function ck(a){if(!a)throw Error("exact check "+checks);checks++;}
const gd=(a,b)=>b===0n?(a<0n?-a:a):gd(b,a%b);
function F(x,y=1n){if(!x)return [0n,1n];const g=gd(x,y)*(y<0n?-1n:1n);return [x/g,y/g];}
const Z=F(0n),O=F(1n);
const add=(a,b)=>F(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
const neg=a=>[-a[0],a[1]];
const mul=(a,b)=>F(a[0]*b[0],a[1]*b[1]);
const div=(a,b)=>F(a[0]*b[1],a[1]*b[0]);
const half=a=>F(a[0],2n*a[1]);
const eq=(a,b)=>a[0]===b[0]&&a[1]===b[1];
const n=8;
const mat=f=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>f(i,j)));
const prod=(A,B)=>mat((i,j)=>A[i].reduce((v,a,k)=>add(v,mul(a,B[k][j])),Z));
const scal=(a,A)=>mat((i,j)=>mul(a,A[i][j]));
const plus=(A,B)=>mat((i,j)=>add(A[i][j],B[i][j]));
const trace=A=>A.reduce((v,row,i)=>add(v,row[i]),Z);
const id=mat((i,j)=>i===j?O:Z), zero=scal(Z,id);
const C=mat((i,j)=>j===i+1&&i%2===0?O:i===j+1&&j%2===0?neg(O):Z); // J=-C^-1=C
const sign=(a,b)=>{let k=0;while(a){let d=a&-a;a^=d;let v=b&(d-1);while(v){v&=v-1;k++;}}return k%2?neg(O):O;};
const poly=()=>Array(1<<n).fill(Z);
function pm(A,B){const p=poly();for(let i=0;i<A.length;i++)if(A[i][0])for(let j=0;j<B.length;j++)if(B[j][0]&&!(i&j))p[i|j]=add(p[i|j],mul(sign(i,j),mul(A[i],B[j])));return p;}
function pd(a,A){let C=poly(),v=1<<a;for(let i=0;i<A.length;i++)if(i&v)C[i^v]=mul(A[i],sign(v,i^v));return C;}
function delta(A){let z=poly();for(let i=0;i<n;i+=2){let p=pd(i+1,pd(i,A));z=z.map((x,k)=>add(x,p[k]));}return z;}
function deg2(K){const p=poly();for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)p[(1<<i)|(1<<j)]=K[i][j];return p;}
let seed=3857n;
function rand(){seed=(48271n*seed)%2147483647n;return seed%11n-5n;}
for(let j=0;j<80;j++){
 const t=F(BigInt(1+j%9),BigInt(1+j%7)), gs=[];
 for(let l=0;l<3;l++){
  const K=[],r=[],use=[!(j%3===0&&l===2),true];
  const w=F(BigInt(l+1));
  for(let h=0;h<2;h++){const a=rand(),b=rand();K.push([[a,b],[b,-a]]);r.push(add(mul(t,t),F(a*a+b*b)));}
  const T=mat((i,j)=>{if((i<4)!==(j<4)||!use[i>>2])return Z;let a=i%4,b=j%4,h=i>>2;return a<2&&b>=2?F(K[h][a][b-2]):a>=2&&b<2?F(-K[h][b][a-2]):Z;});
  const A=mat((i,j)=>{if((i<4)!==(j<4)||!use[i>>2])return Z;return div(add(i===j?t:Z,neg(T[i][j])),r[i>>2]);});
  const B=mul(w,use[0]?mul(r[0],r[1]):r[1]);
  const s=deg2(prod(C,A)), p2=pm(s,s).map(half);
  const body=poly();body[0]=O;const rho=body.map((v,i)=>mul(B,add(add(v,s[i]),p2[i])));
  const d=delta(rho);ck(eq(d[0],mul(B,half(trace(A)))));
  gs.push({A,B,rho,d});
 }
 let B=Z,A=zero,A2=zero,Abs2=zero,AT=zero;
 for(const {A:M,B:w} of gs){B=add(B,w);A=plus(A,scal(w,M));A2=plus(A2,scal(w,prod(M,M)));Abs2=plus(Abs2,scal(w,prod(mat((i,j)=>M[j][i]),M)));AT=plus(AT,scal(mul(w,trace(M)),M));}
 A=scal(div(O,B),A);A2=scal(div(O,B),A2);Abs2=scal(div(O,B),Abs2);AT=scal(div(O,B),AT);
 const dr=plus(scal(neg(O),A2),scal(half(O),plus(AT,scal(neg(trace(A)),A))));
 const dA2=deg2(prod(C,dr));const K=deg2(prod(C,A));
 for(let i=0;i<n;i++)for(let j=0;j<n;j++)ck(eq(half(add(A[i][j],A[j][i])),mul(t,Abs2[i][j])));
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){const k=(1<<i)|(1<<j);const d=gs.reduce((x,o)=>add(x,o.d[k]),Z);ck(eq(dA2[k],add(div(d,B),neg(mul(half(trace(A)),K[k])))));}
}
console.log(JSON.stringify({exact_checks:checks}));
