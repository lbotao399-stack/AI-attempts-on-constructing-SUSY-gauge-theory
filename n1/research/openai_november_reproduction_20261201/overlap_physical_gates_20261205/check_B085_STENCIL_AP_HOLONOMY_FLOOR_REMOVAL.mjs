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

let checks=0;
function check(x,m){ok(x,m);checks++;}
for(const T of [2,3,4,5])for(const W of [2,3,4])for(const mask of [0,1,(1<<W)-2,(1<<W)-1]){
 const n=T*W, L=z(n,n);
 function edge(i,j,sign){L[i][i]=add(L[i][i],f(1));L[j][j]=add(L[j][j],f(1));L[i][j]=sub(L[i][j],f(sign));L[j][i]=sub(L[j][i],f(sign));}
 for(let x=0;x<W;x++)for(let t=0;t<T;t++){
  edge(x*T+t,((x+1)%W)*T+t,1);
  edge(x*T+t,x*T+(t+1)%T,t===T-1&&(mask&(1<<x))?-1:1);
 }
 const good=Array.from({length:W},(_,j)=>!!(mask&(1<<j))).filter(Boolean).length;
 if(good){
  const D=minus(L,scale(f(good,10*W*Math.max(T,W)**2),I(n)));
  for(let i=1;i<=n;i++){const j=Array.from({length:i},(_,k)=>k);check(gauss(cut(D,j,j))[0]>0n,"exact tested twisted graph gap");}
 }else check(same(mm(L,R(Array.from({length:n},()=>[1]))),z(n,1)),"AP compensated resonance");
}
for(const a of [f(1,60),f(1,3),f(1),f(6)])for(const g of [f(0),f(1,6),f(1),f(13)]){
 let J=0;while(sub(mul(a,f(2**J)),g)[0]<0n)J++;
 const tail=f(8,7*2**(3*J)), cap=mul(f(8,7),g[0]===0n||sub(a,g)[0]>=0n?f(1):mul(mul(div(a,g),div(a,g)),div(a,g)));
 check(sub(cap,tail)[0]>=0n,"dyadic floor cutoff sum");
}
console.log(checks+" exact holonomy-gap and finite-volume dyadic checks.");
