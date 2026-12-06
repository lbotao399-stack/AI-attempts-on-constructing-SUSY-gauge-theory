// Exact rational hard/soft Schur checks on quaternionic-doubled 2-plane fixture.
function ok(x,m){if(!x)throw Error(m);}
const ab=x=>x<0n?-x:x;
function gcd(a,b){a=ab(a);b=ab(b);while(b){[a,b]=[b,a%b];}return a||1n;}
function f(a,b=1){a=BigInt(a);b=BigInt(b);ok(b!==0n,"zero divisor");if(b<0n){a=-a;b=-b;}let g=gcd(a,b);return [a/g,b/g];}
const add=(a,b)=>f(a[0]*b[1]+a[1]*b[0],a[1]*b[1]);
const mul=(a,b)=>f(a[0]*b[0],a[1]*b[1]);
const sub=(a,b)=>add(a,f(-b[0],b[1]));
const div=(a,b)=>f(a[0]*b[1],a[1]*b[0]);
const eq=(a,b)=>a[0]===b[0]&&a[1]===b[1];
const R=A=>A.map(r=>r.map(x=>f(x)));
const I=n=>R(Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>+(i===j))));
const tr=A=>A[0].map((_,j)=>A.map(r=>r[j]));
const plus=(A,B)=>A.map((r,i)=>r.map((x,j)=>add(x,B[i][j])));
const minus=(A,B)=>A.map((r,i)=>r.map((x,j)=>sub(x,B[i][j])));
const scale=(a,A)=>A.map(r=>r.map(x=>mul(a,x)));
function mm(A,B){return A.map(r=>B[0].map((_,j)=>r.reduce((v,a,k)=>add(v,mul(a,B[k][j])),f(0))));}
const chain=(...a)=>a.reduce(mm);
const same=(A,B)=>A.every((r,i)=>r.every((x,j)=>eq(x,B[i][j])));
const merge=(A,B,C,D)=>A.map((r,i)=>r.concat(B[i])).concat(C.map((r,i)=>r.concat(D[i])));
function gauss(A,inv=false){
 const n=A.length,identity=I(n);A=A.map((r,i)=>r.concat(identity[i]));let det=f(1);
 for(let j=0;j<n;j++){
  let i=j;while(i<n&&A[i][j][0]===0n)i++;
  if(i===n){ok(!inv,"singular inverse");return f(0);}
  if(i!==j){[A[j],A[i]]=[A[i],A[j]];det=f(-det[0],det[1]);}
  const p=A[j][j];det=mul(det,p);A[j]=A[j].map(v=>div(v,p));
  for(let k=0;k<n;k++)if(k!==j){const a=A[k][j];A[k]=A[k].map((v,l)=>sub(v,mul(a,A[j][l])));}
 }return inv?A.map(r=>r.slice(n)):det;
}


const sc=(A,a)=>scale(f(a),A),zr=R([[0,0],[0,0]]),I2=I(2),I4=I(4);
const C=merge(zr,I2,sc(I2,-1),zr);
const dup=A=>merge(A,zr,zr,tr(A));const sum=A=>A.reduce(add,f(0)),trace=A=>sum(A.map((r,i)=>r[i]));
const sq=x=>mul(x,x),abq=x=>f(ab(x[0]),x[1]),ge=(x,y)=>sub(x,y)[0]>=0n;
let n=0;function check(x,m){ok(x,m);n++;}
function pf(Z){return add(sub(mul(Z[0][1],Z[2][3]),mul(Z[0][2],Z[1][3])),mul(Z[0][3],Z[1][2]));}
function Dpf(Z,E){
 let out=f(0);
 for(const [i,j,k,l,sign] of [[0,1,2,3,1],[0,2,1,3,-1],[0,3,1,2,1]])
   out=add(out,mul(f(sign),add(mul(E[i][j],Z[k][l]),mul(Z[i][j],E[k][l]))));
 return out;
}
function adj(Z){
 const out=R(Array.from({length:4},()=>Array(4).fill(0)));
 for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){
  const E=R(Array.from({length:4},()=>Array(4).fill(0)));E[i][j]=f(1);E[j][i]=f(-1);
  out[j][i]=Dpf(Z,E);out[i][j]=sub(f(0),out[j][i]);
 }return out;
}
for(const d of [f(1,10),f(1,2),f(1),f(2)])for(const [a,b,c] of [[0,0,0],[0,2,0],[1,3,2],[2,1,-2],[3,4,1]]){
 const M=dup(R([[a,c],[-c,b]])),Mp=plus(M,dup(R([[1,0],[0,0]])));
 const G=gauss(plus(M,scale(d,I4)),true),Gp=gauss(plus(Mp,scale(d,I4)),true);
 const T=minus(I4,scale(d,G)),Tp=minus(I4,scale(d,Gp)),L=scale(d,chain(G,minus(Mp,M),Gp));
 check(same(minus(Tp,T),L),"exact ordered PV change");
 check(same(mm(tr(T),C),mm(C,T)),"charge transpose preserved");
 check(same(minus(scale(f(1,2),plus(T,tr(T))),mm(tr(T),T)),scale(d,chain(tr(G),scale(f(1,2),plus(M,tr(M))),G))),"firm accretivity identity");
 const Z=mm(C,T),Zp=mm(C,Tp),E=mm(C,L),mid=scale(f(1,2),plus(Z,Zp));
 check(eq(pf(Z),div(mul(pf(C),pf(mm(C,M))),pf(mm(C,plus(M,scale(d,I4)))))), "positive Pfaffian ratio incl zeros");
 check(eq(sub(pf(Zp),pf(Z)),mul(f(1,2),trace(mm(adj(mid),E)))),"exact integrated cofactor incl zeros");
 const mark=minus(Mp,M),ret=chain(Gp,adj(mid),C,G);
 check(eq(mul(f(2),Dpf(mid,E)),mul(d,trace(mm(ret,mark)))),"literal pin cyclic trace");
}
for(const u of [f(0),f(1,4),f(1,2),f(1)])for(const v of [f(0),f(1,3),f(1)]){
 const r=sq(u),rp=sq(v),l=abq(sub(r,rp));
 check(ge(l,sq(sub(u,v))),"zero-safe clipping");
 if(add(r,rp)[0]>0n)check(ge(div(sq(l),add(r,rp)),sq(sub(u,v))),"relative clipping");
}
console.log(n+" exact positive PV, native ordered pin and singular Hellinger checks.");
