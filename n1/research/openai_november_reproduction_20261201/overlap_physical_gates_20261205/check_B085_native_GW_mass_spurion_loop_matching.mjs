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

let nChecks=0,nRegular=0,nSingular=0;
const ok=x=>{if(!x)throw Error('failed '+nChecks);nChecks++};
const sc0=(a)=>sc(a,q(-1));
const Tr=A=>A.reduce((b,r,j)=>add(b,r[j]),z);
function select(n,is){return matrix(is.length,n,(i,j)=>is[i]===j?o:z);}
function compress(Q,A){return mx(Q,A,t(Q))}
function miss(Q,K){let P=mm(t(Q),Q);return mx(Q,sc0(mx(K,ms(I(K.length),P),K)),t(Q));}
for(let seed=1;seed<=192;seed++){
 const G=matrix(6,6,(i,j)=>i===j?q(i<3?1:-1):z);let O=I(6);
 for(let j=0;j<3;j++){let F=rot(6,j,j+3,q(1+(seed*3+j)%9,7));if(seed%6===0&&j===0){F[j][j]=F[j+3][j+3]=q(-1);F[j][j+3]=F[j+3][j]=z;}O=mm(O,F);}
 const W=mm(rot(6,0,1,q(1+seed%5,7)),rot(6,3,5,q(1+seed%9,11)));O=mx(W,O,t(W));
 const In=I(6),D=sc(ma(In,O),q(1,2)),J=ms(In,D),m=q(1+seed%5,17),Dm=ma(D,sc(J,m)),Sm=mm(J,solve(Dm,In));
 ok(same(ma(mx(J,G,D),mx(D,G,J)),sc(In,z)));
 if(seed%6===0){
  nSingular++;
  for(const p of [0,3]){let w=I(6)[p],wv=mv(W,w);ok(mv(D,wv).every(y=>eq(y,z)));ok(mv(Sm,wv).every((y,i)=>eq(y,div(wv[i],m))));}
  continue;
 }
 nRegular++;
 const K=ms(solve(D,In),In),K2=mm(K,K),Q1=select(6,[0,1,3,4]),Q2=select(4,[1,2]),Q=mm(Q2,Q1);
 ok(same(K,sc0(t(K))));ok(same(ma(mm(G,K),mm(K,G)),sc(In,z)));ok(eq(Tr(K),z));
 ok(same(Sm,mm(K,solve(ma(In,sc(K,m)),In))));
 ok(same(sc(ma(Sm,t(Sm)),div(o,mul(q(2),m))),mm(sc0(K2),solve(ms(In,sc(K2,sq(m))),In))));
 const Kc=compress(Q,K),B=mx(ms(In,mm(t(Q),Q)),K,t(Q));
 ok(same(compress(Q,sc0(K2)),ma(sc0(mm(Kc,Kc)),mm(t(B),B))));
 ok(same(miss(Q,K),ma(compress(Q2,miss(Q1,K)),miss(Q2,compress(Q1,K)))));
}
console.log(JSON.stringify({checks:nChecks,regular:nRegular,singular:nSingular}));
