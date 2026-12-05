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
let tests=0;
const ok=x=>{if(!x)throw Error("failed " + tests);tests++};
for(let k=1;k<=256;k++){
 const n=6,m=4,ii=[0,1,3,4],G=I(n).map((v,i)=>i<3?v:scale(v,q(-1))),U=matrix(n,m,(i,j)=>i===ii[j]?o:z),Gt=mx(t(U),G,U),P=mm(U,t(U));
 let O=I(n);for(let j=0;j<3;j++){let F=rot(n,j,j+3,q(1+(k+j)%9,7));if(k%4===0&&j===0){F[j][j]=q(-1);F[j+3][j+3]=o;F[j][j+3]=F[j+3][j]=z;}O=mm(O,F);}
 let L=mm(rot(n,0,1,q(1+k%5,9)),rot(n,3,5,q(1+k%7,11)));O=mx(L,O,t(L));
 let D=sc(ma(I(n),O),q(1,2)),a=q(1+k%7,11),M=ma(D,sc(P,a)),B=ma(mm(t(D),D),sc(P,a));
 const V=matrix(m,m,(i,j)=>q((k+7*i+11*j)%19-9,131)),Z=matrix(n,m,(i,j)=>q((3*k+5*i+7*j)%17-8,163));
 const R=ma(mm(U,V),mm(t(D),Z)),X=solve(M,ms(U,R)),Y=mx(G,X,Gt),S=mx(G,R,Gt);
 const T=mm(t(U),solve(M,U)),Tc=ma(mm(t(U),X),mm(t(Y),R)),E=ms(T,Tc),Hc=mm(Gt,Tc),F=mm(Gt,E);
 const W=ma(sc(mm(t(V),V),div(o,a)),mm(t(Z),Z)),W0=mm(t(R),solve(B,R));
 if(k%4===0)cases.bare_zero++;else cases.regular++;if([2,5].some(i=>R[i].some(v=>v[0])))cases.off_port++;
 ok(same(ms(U,mm(t(M),Y)),S));ok(same(E,mm(t(S),solve(M,R))));
 ok(same(Hc,t(Hc)));ok(same(F,mx(t(R),G,solve(M,R))));
 ok(psd(ms(W0,F)));ok(psd(ma(W0,F)));
 ok(psd(ms(W,W0)));ok(psd(ms(W,F)));ok(psd(ma(W,F)));
 const L0=solve(B,R),v0=sc(mm(t(U),L0),a),z0=mm(D,L0);
 ok(same(R,ma(mm(U,v0),mm(t(D),z0))));
 ok(same(W0,ma(sc(mm(t(v0),v0),div(o,a)),mm(t(z0),z0))));
}
console.log(JSON.stringify({checks:tests,cases}));
