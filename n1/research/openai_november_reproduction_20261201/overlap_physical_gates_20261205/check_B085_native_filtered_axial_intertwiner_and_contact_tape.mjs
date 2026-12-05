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
let checks=0, regular=0, singular=0;
const ok=x=>{if(!x)throw Error("failed "+checks);checks++};
for(let s=1;s<=36;s++){
 let D=matrix(n,n,()=>z),B=matrix(n,n,()=>z),F=matrix(n,n,()=>z),loc=matrix(n,n,()=>z), filtered=matrix(n,n,()=>z);
 let zeros=[];
 for(let l=0;l<2;l++){
 const zz=(s%5===0&&l===0), hard=(s%4===0&&l===1);
 let u=q(1+(s+l)%5,7),den=add(o,sw(u)),c=div(sub(o,sw(u)),den),h=div(add(u,u),den);if(zz){c=z;h=o;}if(hard){c=o;h=z;}
 const d=sw(c),e=mul(c,h);let Z=[[d,z,neg(e),z],[z,d,z,neg(e)],[e,z,d,z],[z,e,z,d]],Zs=ms(I(4),Z);
 let f=hard?o:div(o,h),U=sc(Zs,f),b=hard?matrix(4,4,()=>z):sc(ma(I(4),U),q(1,2));const zinv=zz?matrix(4,4,()=>z):solve(Z,I(4)),v=zz?I(4):mm(ms(I(4),mm(b,b)),zinv),g=mm(mm(b,b),zinv);
 for(let i=0;i<4;i++)for(let j=0;j<4;j++){D[4*l+i][4*l+j]=Z[i][j];B[4*l+i][4*l+j]=b[i][j];F[4*l+i][4*l+j]=i===j?f:z;loc[4*l+i][4*l+j]=v[i][j];filtered[4*l+i][4*l+j]=g[i][j];}if(zz)zeros.push(0,1,2,3);
 }
 const U=mm(ms(Id,D),F),J=mm(G,U),A=mm(charge,D),C1=sc(mm(loc,chargeInv),q(-1)),C2=sc(mm(filtered,chargeInv),q(-1));
 ok(same(mm(B,J),mm(G,B)));ok(same(ma(mm(t(J),A),mm(A,J)),E));ok(same(mm(t(B),charge),mm(charge,B)));
 if(zeros.length)singular++;else regular++;
 const nz=ind.filter(i=>!zeros.includes(i)), p0=pf(take(A,nz));
 for(const M of rr(1<<n,b=>ind.filter((_,i)=>b&(1<<i))).filter(a=>a.length%2===0)){
  const omitted=ind.filter(i=>!M.includes(i)),lhs=mul(q(sign(M,omitted)),pf(take(A,omitted)));
  const rhs=mul(p0,sumOver(M));
  function sumOver(M){
    if(zeros.some(i=>!M.includes(i)))return z;
    const Mbar=M.filter(i=>!zeros.includes(i));
    const small=parts(Mbar,Mbar).reduce((y,H)=>{const P=Mbar.filter(i=>!H.includes(i));return add(y,mul(q(sign(H,P)),mul(pf(take(C1,H)),pf(take(C2,P)))));},z);
    return mul(q(sign(zeros,Mbar)),small);
  }
  ok(eq(lhs,rhs));
 }
}
console.log(JSON.stringify({checks,regular,singular}));
