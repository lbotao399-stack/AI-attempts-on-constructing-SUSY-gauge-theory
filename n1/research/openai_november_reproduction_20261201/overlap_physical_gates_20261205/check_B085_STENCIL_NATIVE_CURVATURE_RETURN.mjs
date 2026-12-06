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

function power(A,n){let B=I(A.length);for(let j=0;j<n;j++)B=mm(B,A);return B;}
let cases=0,checks=0;
function check(yes,why){ok(yes,why);checks++;}
for(const v of [f(1,100),f(1,50),f(1,40)])for(const q of [f(1,3),f(1,2),f(2,3)])for(const cov of [1,2,3]){
 const o=I(4),a=[0,1],b=[2,3],fb=dg([f(0),f(0),q,f(1)]);
 o[0][0]=f(3,5);o[0][2]=f(4,5);o[2][0]=f(-4,5);o[2][2]=f(3,5);
 o[1][1]=f(5,13);o[1][3]=f(12,13);o[3][1]=f(-12,13);o[3][3]=f(5,13);
 const pi=chain(o,dg([f(0),f(1),f(0),f(0)]),tr(o));
 const A=chain(o,dg([f(0),v,f(1,2),f(3,4)]),tr(o)),AP=mm(pi,A);
 const L=dg([f(0),v,mul(f(40),v),mul(f(60),v)]),U=R([[5,0,0,cov],[0,5,cov,0],[0,cov,5,1],[cov,0,1,5]]);
 const k=cut(plus(A,U),b,b),ki=gauss(k,true), X=cut(mm(pi,fb),[0,1,2,3],b);
 const C=cut(mm(pi,plus(minus(mm(fb,A),mm(A,fb)),mm(fb,U))),[0,1,2,3],b);
 check(PSD(U)&&PSD(minus(scale(f(14),plus(A,U)),L)),"native-form analog");
 check(same(minus(mm(X,k),mm(AP,X)),C),"curvature-only source equation");
 check(!same(C,z(4,2)),"noncommuting marked return exercised");
 check(same(mm(pi,pi),pi)&&same(mm(AP,pi),AP),"exact kernel excluded");
 const B=R([[2,-1],[3,1],[-4,2],[5,1]]),HB=cut(B,b,[0,1]),target=mm(X,HB);
 for(let n=0;n<=5;n++){
  let P=z(4,2);for(let j=0;j<n;j++)P=plus(P,chain(power(AP,j),C,power(ki,j+1),HB));
  const tail=chain(power(AP,n),X,power(ki,n),HB);
  check(same(plus(P,tail),target),"same-anchor exact finite tail");
 }
 cases++;
}
console.log(cases+" exact noncommuting configurations, "+checks+" rational assertions.");
