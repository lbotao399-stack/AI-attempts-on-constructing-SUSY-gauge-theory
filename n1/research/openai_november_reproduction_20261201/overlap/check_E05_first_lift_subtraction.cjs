// Exact Node replay for overlap E05: normalized plus Gaussian, zero modes,
// first physical shell signs, finite local cell moments and normal inverse polynomial.
let checks=0; const ck=(v,msg)=>{if(!v)throw Error(msg);checks++;};
function gcd(a,b){if(a<0n)a=-a;if(b<0n)b=-b;while(b)[a,b]=[b,a%b];return a||1n;}
const q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b;}const g=gcd(a,b);return [a/g,b/g];};
const add=([a,b],[c,d])=>q(a*d+b*c,b*d), neg=([a,b])=>[-a,b], sub=(a,b)=>add(a,neg(b));
const mul=([a,b],[c,d])=>q(a*c,b*d), div=([a,b],[c,d])=>q(a*d,b*c), eq=([a,b],[c,d])=>a===c&&b===d;
const z=q(0), o=q(1);
const idx=n=>Array.from({length:n},(_,i)=>i);
function par(a){let n=0;while(a){n^=a&1;a>>=1;}return n;}
function grprod(A,B){const R=new Map();for(const [a,u] of A)for(const [b,v] of B){
 if(a&b)continue;let s=0;for(let i=0;i<10;i++)if(a&(1<<i))s^=par(b&((1<<i)-1));
 const k=a|b,w=mul(u,v);R.set(k,add(R.get(k)||z,s?neg(w):w));
}return R;}
const c=(i,j)=>i===j?z:((i===0&&j===1)?o:q(-1));
const vv=(i,j)=>1<<i|1<<j;
for(const [u,v] of [[q(3,5),q(4,5)],[q(5,13),q(12,13)],[q(8,17),q(15,17)]])
for(let d1=0;d1<=9;d1++)for(let d2=1;d2<=8;d2++){
 const ds=[q(d1,9),q(d2,8)], row=[u,v];
 const L=idx(2).map(i=>idx(2).map(j=>add(i===j?ds[i]:z,mul(row[i],row[j]))));
 const pf=sub(mul(L[0][0],L[1][1]),mul(L[0][1],L[1][0]));ck(pf[0]>0n,"lift");
 const g=[[div(L[1][1],pf),div(neg(L[0][1]),pf)],[div(neg(L[1][0]),pf),div(L[0][0],pf)]];
 const a=g.map(r=>add(mul(r[0],u),mul(r[1],v))), sc=sub(o,add(mul(a[0],u),mul(a[1],v)));
 const matrix=(i,j)=>{
  if(j<4)return mul(L[i>>1][j>>1],c(i%2,j%2));
  if(i<4)return neg(mul(row[i>>1],c(i%2,j%2)));
  return c(i%2,j%2);
 };
 let F=new Map([[0,o]]);
 for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)F=grprod(F,new Map([[0,o],[vv(i,j),matrix(i,j)]]));
 ck(eq(F.get(15)||z,pf),"fine pf");
 ck(eq(F.get(63)||z,mul(pf,mul(sc,o))),"complete Schur pf");
 ck(eq(F.get(63)||z,mul(ds[0],ds[1])),"same original vacuum incl zero");
 for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){
  const raw=grprod(new Map([[vv(i,j),o]]),F), cv=mul(g[i>>1][j>>1],c(i%2,j%2));
  const low=mul(mul(a[i>>1],a[j>>1]),c(i%2,j%2));
  ck(eq(raw.get(15)||z,mul(pf,cv)),"centered plus convention");
  ck(eq(raw.get(63)||z,mul(pf,add(mul(sc,cv),low))),"complete retained source");
  if(d1===0)ck(eq(mul(pf,mul(sc,cv)),z),"Pf-zero high coefficient vanishes");
 }

 // Full terminating C04 tag factorization, with tags placed LEFT of each
 // field in the original source. Global mask order is (lambda,chi,eta).
 let full=F;
 for(let i=0;i<4;i++)full=grprod(full,new Map([[0,o],[vv(i,6+i),q(-1)]]));
 let schur=new Map([[0,pf],[vv(4,5),mul(pf,sc)]]);
 const ret=new Map();
 for(let i=0;i<4;i++)schur=grprod(schur,new Map([[0,o],[vv(4+i%2,6+i),neg(a[i>>1])]]));
 for(let i=0;i<16;i++)ret.set(i<<6,schur.get((i<<6)|48)||z);
 for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)
  schur=grprod(schur,new Map([[0,o],[vv(6+i,6+j),neg(mul(g[i>>1][j>>1],c(i%2,j%2)))]]));
 let directly=new Map([[0,o],[vv(0,1),ds[0]],[vv(2,3),ds[1]],[15,mul(ds[0],ds[1])]]);
 for(let i=0;i<4;i++)directly=grprod(directly,new Map([[0,o],[vv(i,6+i),q(-1)]]));
 for(let k=0;k<16;k++){
  for(let l=0;l<4;l++){
   const form=(k<<6)|(l<<4);
   ck(eq(full.get(form|15)||z,schur.get(form)||z),"full fixed coarse C04 left tags");
  }
  const form=k<<6;
  ck(eq(directly.get(form|15)||z,schur.get(form|48)||z),"same original full raw left-tag polynomial at every mass");
 }
 // At a physical vacuum zero the high-only two-tag coefficient is zero.
 if(d1===0)ck(eq(ret.get(0)||z,z),"retained scalar is original Pf zero");

}
const rho=[q(225,64),q(-525,8),q(945,4)];
const moment=k=>k%2?z:q(1n,BigInt(k+1)*2n**BigInt(k));
for(let k=0;k<=5;k++){const x=rho.reduce((s,b,j)=>add(s,mul(b,moment(k+2*j))),z);ck(eq(x,k?z:o),"cell moment");}
const tv=rho.reduce((s,b,j)=>add(s,mul(b[0]<0n?neg(b):b,moment(2*j))),z);ck(eq(tv,q(191,16)),"cell TV bound");
const mm=(a,b)=>a.map(r=>b[0].map((_,j)=>r.reduce((s,v,i)=>add(s,mul(v,b[i][j])),z)));
const tr=a=>a[0].map((_,j)=>a.map(r=>r[j]));
const sm=(a,b)=>a.map((r,i)=>r.map((x,j)=>add(x,b[i][j])));
const fac=(a,k)=>a.map(r=>r.map(x=>mul(k,x)));
const same=(a,b)=>a.every((r,i)=>r.every((x,j)=>eq(x,b[i][j])));
const I=[[o,z],[z,o]];
for(let i=1;i<=10;i++)for(let j=1;j<=10;j++){
 const L=[[q(i,10),q(j,20)],[q(-j,50),q(i+1,10)]], Ls=tr(L), M=mm(Ls,L), R=sm(I,fac(M,q(-1,9)));
 let P=I, A=[[z,z],[z,z]];
 for(let k=0;k<=8;k++){
  A=sm(A,P);P=mm(P,R);const G=fac(mm(A,Ls),q(1,9));
  ck(same(mm(M,G),mm(sm(I,fac(P,q(-1))),Ls)),"finite inverse polynomial");
 }
}
console.log(checks + ' exact assertions passed');

