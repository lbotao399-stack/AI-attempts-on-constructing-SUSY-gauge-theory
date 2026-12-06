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
const psd=A=>same(A,tr(A))&&A[0][0][0]>=0n&&A[1][1][0]>=0n&&gauss(A)[0]>=0n;

const cut=(A,r,c)=>r.map(i=>c.map(j=>A[i][j]));
const z=(n,m)=>Array.from({length:n},()=>Array(m).fill(f(0)));
const dg=a=>a.map((v,i)=>a.map((_,j)=>i===j?v:f(0)));
function aligned(A,inds,n){const r=z(n,n);inds.forEach((u,i)=>inds.forEach((v,j)=>r[u][v]=A[i][j]));return r;}
function PSD(A){if(!same(A,tr(A)))return false;for(let k=1;k<2**A.length;k++){
 const ix=A.map((_,i)=>i).filter(i=>k&(1<<i));if(gauss(cut(A,ix,ix))[0]<0n)return false;
}return true;}
let fixtures=0;
for(const a of [1,2,8])for(const b of [1,3,9])for(const u of [1,4])for(const tau of [f(1),f(1,5)]){
 const A=dg([f(0),f(1,1+a*a),f(1,1+a*a),f(1,1+b*b),f(1,1+b*b)]);
 const S=z(5,5);S[1][2]=f(a,1+a*a);S[2][1]=f(-a,1+a*a);S[3][4]=f(b,1+b*b);S[4][3]=f(-b,1+b*b);
 const U=R([[4,1,0,1,0],[1,3,1,0,0],[0,1,4,u,0],[1,0,u,9,-1],[0,0,0,-1,4]]);
 ok(PSD(U),"curvature comparator PSD");
 const J=R([[1],[3],[-2],[1],[1]]),B=plus(plus(A,scale(mul(tau,tau),I(5))),U),inds=[1,2,3,4];
 const C=aligned(gauss(cut(B,inds,inds),true),inds,5),Ri=plus(A,scale(mul(tau,tau),I(5)));
 const R0=aligned(gauss(cut(Ri,inds,inds),true),inds,5);
 ok(PSD(minus(gauss(B,true),C)),"compressed inverse dominated by full");
 ok(same(R0,plus(C,chain(C,U,R0))),"exact zero-complement screened resolvent identity");
 const Y=chain(S,R0,J),Y0=chain(S,C,J),Y1=chain(S,C,U,R0,J);
 ok(same(Y,plus(Y0,Y1)),"true anchored odd row split");
 ok(PSD(minus(C,chain(C,tr(S),S,C))),"screened row energy estimate");
 fixtures++;
}
console.log("exact zero-complement screened inverse and anchored odd-row fixtures",fixtures);
