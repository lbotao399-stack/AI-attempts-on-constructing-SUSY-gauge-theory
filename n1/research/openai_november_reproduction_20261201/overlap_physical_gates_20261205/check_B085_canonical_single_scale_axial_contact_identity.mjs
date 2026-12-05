const abs=x=>x<0n?-x:x;
const gcd=(a,b)=>b?gcd(b,a%b):abs(a);
const q=(n,d=1n)=>{n=BigInt(n);d=BigInt(d);if(!d)throw Error("zero divisor");let g=gcd(n,d)*(d<0n?-1n:1n);return [n/g,d/g]};
const add=(a,b)=>q(a[0]*b[1]+a[1]*b[0],a[1]*b[1]),neg=a=>q(-a[0],a[1]),sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>q(a[0]*b[1],a[1]*b[0]),eq=(a,b)=>sub(a,b)[0]===0n, ge=(a,b)=>sub(a,b)[0]>=0n;
const z=q(0),o=q(1),I=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?o:z)),t=A=>A[0].map((_,i)=>A.map(r=>r[i])),dot=(v,w)=>v.reduce((s,x,i)=>add(s,mul(x,w[i])),z),mv=(A,v)=>A.map(r=>dot(r,v)),mm=(A,B)=>t(t(B).map(v=>mv(A,v))),vec=(a,b,f)=>a.map((x,i)=>f(x,b[i])),mat=(A,B,f)=>A.map((v,j)=>vec(v,B[j],f)), scale=(v,s)=>v.map(x=>mul(x,s));
function sol(A,r){let M=A.map((row,i)=>[...row,r[i]]),n=M.length;for(let i=0;i<n;i++){let k=M.findIndex((row,j)=>j>=i&&!!row[i][0]);if(k<0)return null;[M[i],M[k]]=[M[k],M[i]];M[i]=M[i].map(x=>div(x,M[i][i]));for(let j=0;j<n;j++)if(j!==i)M[j]=vec(M[j],scale(M[i],M[j][i]),sub)}return M.map(r=>r[n]);}
const sq=x=>mul(x,x);

const sc=(M,f)=>M.map(r=>scale(r,f)),ma=(A,B)=>mat(A,B,add),ms=(A,B)=>mat(A,B,sub),cases={regular:0,bare_zero:0,off_port:0};
function matrix(n,m,f){return Array.from({length:n},(_,i)=>Array.from({length:m},(_,j)=>f(i,j)))}
const solve=(A,B)=>t(t(B).map(v=>{const a=sol(A,v);if(!a)throw Error("failed solve");return a;}));
const same=(A,B)=>A.every((r,i)=>r.every((x,j)=>eq(x,B[i][j])));
const mx=(A,B,C)=>mm(mm(A,B),C);
function det(A){if(!A.length)return o;return A[0].reduce((x,y,i)=>add(x,mul(i%2?neg(y):y,det(A.slice(1).map(r=>r.filter((_,j)=>i!==j))))),z);}
function psd(A){if(!same(A,t(A)))return false;const n=A.length;for(let k=1;k<(1<<n);k++){let i=[];for(let j=0;j<n;j++)if(k&(1<<j))i.push(j);if(!ge(det(i.map(j=>i.map(l=>A[j][l]))),z))return false;}return true}
function rot(n,i,j,u){let O=I(n),d=add(o,sq(u));O[i][i]=O[j][j]=div(sub(o,sq(u)),d);O[i][j]=neg(div(add(u,u),d));O[j][i]=neg(O[i][j]);return O;}


const take=(A,k)=>k.map(i=>k.map(j=>A[i][j]));
const pf=A=>!A.length?o:A[0].slice(1).reduce((s,x,j)=>add(s,mul(j%2?neg(x):x,pf(take(A,A.map((_,i)=>i).filter(i=>i&&i!==j+1))))),z);
const n=8, Id=I(n), E=matrix(n,n,()=>z);
const charge=matrix(n,n,(i,j)=>{if((i^1)!==j)return z;return q(((i%4<2)?1:-1)*(i%2?-1:1));});
const G=matrix(n,n,(i,j)=>i===j?q(i%4<2?1:-1):z),chargeInv=sc(charge,q(-1));
const rr=(k,f)=>Array.from({length:k},(_,i)=>f(i));
const ind=rr(n,i=>i), sw=sq;
const sign=(A,B)=>A.reduce((s,i)=>s+B.filter(j=>i>j).length,0)%2?-1:1;
const parts=(M,A)=>A.length===0?[[]]:rr(1<<A.length,k=>A.filter((_,i)=>k&(1<<i))).filter(a=>a.length%2===0);

const NN=1<<n;
const idx=rr(NN,k=>ind.filter((_,j)=>k&(1<<j)));
const room=(i,j)=>q(sign(idx[i],idx[j]));
const pmul=(A,B)=>{let T=rr(NN,()=>z);for(let i=0;i<NN;i++)if(A[i][0])for(let j=0;j<NN;j++)if(B[j][0]&&!(i&j))T[i|j]=add(T[i|j],mul(room(i,j),mul(A[i],B[j])));return T};
const ps=(A,x)=>A.map(y=>mul(y,x)), pa=(A,B)=>vec(A,B,add);
const pzero=rr(NN,()=>z);
const gc=d=>idx.map(a=>a.length%2?z:pf(take(sc(chargeInv,d),a)));
const tx=A=>A.map((x,i)=>idx[i].length%2?x:mul(x,q((-1)**(idx[i].length/2+idx[i].filter(j=>j%4>=2).length))));
const raw=A=>idx.map(M=>{if(M.length%2)return z;let omitted=ind.filter(i=>!M.includes(i));return mul(q((-1)**(M.length/2)*sign(M,omitted)),pf(take(A,omitted)));});
function ln(A){let X=ps(A,div(o,A[0]));X[0]=z;let a=X,y=pzero;for(let i=1;i<=4;i++){y=pa(y,ps(a,q(i%2?1:-1,i)));a=pmul(a,X);}return y}
let checks=0,index4=0,index2_negative_control=0;
const ok=x=>{if(!x)throw Error('failed '+checks);checks++};
for(let seed=0;seed<36;seed++){
 let D=matrix(n,n,()=>z);
 for(let j=0;j<2;j++){
  let angle=q(1+(seed+j)%6,7),U=mm(rot(4,0,2,angle),rot(4,1,3,angle)),Z=sc(ma(I(4),U),q(1,2));
  if(seed%6===0)Z=matrix(4,4,(a,b)=>a===b&&a>=2?o:z);
  else if(seed%6===1&&j===0)Z=matrix(4,4,(a,b)=>a===b&&a>=2?o:z);
  else if(seed%6===2&&j===0)Z=matrix(4,4,()=>z);
  for(let a=0;a<4;a++)for(let b=0;b<4;b++)D[4*j+a][4*j+b]=Z[a][b];
 }
 const fine=raw(mm(charge,D));
 for(let N0 of [1n,3n,9n,27n]){
 const iB=q(1n,N0),c0=div(sub(o,iB),q(2)),d=add(c0,iB);
 const scB=A=>A.map((v,i)=>mul(v,q(1n,N0**BigInt(Math.floor(idx[i].length/2)))));
 const Z=pmul(gc(c0),scB(fine)), Zh=scB(pmul(gc(q(-1)),fine)), Zd=pmul(gc(neg(d)),Z), Te=pmul(gc(mul(q(-2),d)),Z);
 const GZh=tx(Zh),TZ=tx(Z);
 for(let i=0;i<NN;i++){
   ok(eq(Zd[i],Zh[i]));
   if(seed%6!==1){ok(eq(GZh[i],Zh[i]));ok(eq(TZ[i],Te[i]));}
 }
 if(seed%6===0){index4++;ok(Zh[0][0]===0n);ok(Zh.some(t=>t[0]));}
 if(seed%6===1){index2_negative_control++;ok(Zh.some((t,i)=>!eq(t,GZh[i])));}
 if(Z[0][0]){const L=ln(Z),Lh=ln(Zh);for(let i=0;i<NN;i++)if(idx[i].length>=4){ok(eq(L[i],Lh[i]));ok(eq(tx(Lh)[i],Lh[i]));}}
 }
}
console.log(JSON.stringify({checks,index4,index2_negative_control}));
