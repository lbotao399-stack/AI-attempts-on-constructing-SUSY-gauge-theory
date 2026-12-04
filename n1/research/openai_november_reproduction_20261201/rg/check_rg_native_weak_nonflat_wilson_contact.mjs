import assert from 'node:assert/strict';
const P=257,mod=x=>(x%P+P)%P;
function pow(a,b){if(b<0)return pow(pow(a,P-2),-b);let x=1;for(;b;b>>=1,a=mod(a*a))if(b&1)x=mod(x*a);return x;}
const G=3;assert.equal(pow(G,128),256);
let checks=1;
for(const N of [4,8,16,32]){
 const R=pow(G,256/(2*N));const C=Array.from({length:7*N+1},(_,i)=>mod(3+5*i+7*i*i));
 const f=k=>C.reduce((z,c,i)=>mod(z+c*pow(R,(i-3*N)*(2*k+1))),0);
 const F=Array.from({length:N},(_,k)=>f(k));
 for(let x=-2*N;x<=2*N;x++){
  const spectral=mod(pow(N,P-2)*F.reduce((z,v,k)=>mod(z+v*pow(R,-x*(2*k+1))),0));
  const images=C.reduce((z,c,j)=>{const d=j-3*N-x;return d%N?z:mod(z+((d/N)%2?-c:c));},0);
  assert.equal(spectral,images);checks++;
 }
}
const near=(a,b,N)=>Math.min((a-b+N)%N,(b-a+N)%N);
let rnd=17;const ran=n=>{rnd=(109*rnd+53)%65521;return rnd%n;};
for(const N of [4,6,12,32,64,128]) for(let n=0;n<=22;n++)for(let t=0;t<75;t++){
 let l=[0,0,0,0],original=l.slice(),h=0;
 for(let j=0;j<=n;j++){
  const m=Array.from({length:4},()=>ran(N));
  h=Math.max(h,m.reduce((z,x,k)=>z+near(x,l[k],N),0));
  l=m;
  if(j<n){const a=ran(4);l[a]=(l[a]+(ran(2)?1:N-1))%N;}
 }
 const dist=l.reduce((a,x,i)=>a+near(x,original[i],N),0);
 assert.ok(1+dist<=(n+1)*(1+h));checks++;
}
const i5=pow(5,P-2);
const c=mod(3*i5),s=mod(4*i5),ms=mod(-s);
const x=[[1,0,0],[0,c,ms],[0,s,c]],y=[[c,0,s],[0,1,0],[ms,0,c]];
const eye=Array.from({length:3},(_,i)=>Array.from({length:3},(_,j)=>i===j?1:0));
const mat=(A,B)=>A.map(r=>B[0].map((_,j)=>r.reduce((a,v,k)=>mod(a+v*B[k][j]),0)));
const add=(A,B)=>A.map((r,i)=>r.map((v,j)=>mod(v+B[i][j])));
const sc=(A,k)=>A.map(r=>r.map(v=>mod(k*v)));
const t=A=>A[0].map((_,i)=>A.map(r=>r[i]));
const tr=A=>mod(A.reduce((a,r,i)=>a+r[i],0));
assert.deepEqual(mat(x,t(x)),eye);assert.deepEqual(mat(y,t(y)),eye);assert.notDeepEqual(mat(x,y),mat(y,x));checks+=3;
const dX=add(x,sc(eye,-1)),dY=add(y,sc(eye,-1));
for(let trial=1;trial<90;trial++){
 const G=add(x,sc(y,trial)),V=add(dX,sc(dY,trial)),W=sc(mat(G,V),-1),L=add(eye,sc(W,-1));
 let T=eye,U=G;
 for(let n=0;n<21;n++){
  assert.deepEqual(mat(L,U),add(G,sc(mat(mat(W,T),G),-1)));checks++;
  const A=add(x,sc(eye,trial)),B=add(y,sc(eye,n));
  assert.equal(tr(mat(add(A,U),add(B,T))),mod(tr(mat(A,B))+tr(mat(A,T))+tr(mat(U,B))+tr(mat(U,T))));checks++;
  T=mat(T,W);U=add(U,mat(T,G));
 }
}
console.log({checks,scope:'AP aliasing, native adjoint rotation fixtures, exact perturbation algebra'});
