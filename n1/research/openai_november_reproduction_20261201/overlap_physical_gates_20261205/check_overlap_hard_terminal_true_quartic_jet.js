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
const Q=R([[1,0,0,0],[0,0,1,0]]),Qt=tr(Q);
let count=0;
for(const a of [1,2])for(const b of [3,7,19])for(const mix of [0,1,2]){
 const H=R([[1,a,0,0],[-a,1,0,0],[0,0,0,0],[0,0,0,0]]);
 const L=R([[0,0,0,0],[0,0,0,0],[0,0,1,b],[0,0,-b,1]]);
 const G=plus(H,L),J=R([[3,0,mix,0],[0,2,0,1],[mix,0,4,0],[0,1,0,5]]);
 const AJ=plus(I(4),chain(J,G,J)),AI=gauss(AJ,true),K=chain(J,AI,J);
 function vals(s){
   const F=plus(L,scale(s,H)), S=plus(L,scale(mul(s,s),H));
   const T=chain(Q,minus(S,chain(F,K,F)),Qt), z=chain(AI,J,F,Qt);
   return [T,z,F,S];
 }
 const W=mm(J,J),D=gauss(G,true);
 ok(same(vals(f(1))[0],chain(Q,gauss(plus(D,W),true),Qt)),"physical Woodbury");
 for(const s of [f(0),f(1,3),f(1,2),f(1)]){
  const [T,z,F,S]=vals(s);
  ok(psd(T)&&psd(minus(T,mm(tr(z),z))),"Schur-vector PSD bound");
  const dT=chain(Q,minus(scale(mul(f(2),s),H),plus(chain(H,K,F),chain(F,K,H))),Qt);
  const dcheck=scale(f(1,2),minus(vals(add(s,f(1)))[0],vals(sub(s,f(1)))[0]));
  ok(same(dT,dcheck),"quadratic attachment derivative");
  for(const v of [f(1,3),f(1,2),f(2)]){
   const t=mul(v,v);
   const A=merge(AJ,scale(v,chain(J,F,Qt)),scale(v,chain(Q,F,J)),plus(I(2),scale(t,chain(Q,S,Qt))));
   ok(eq(gauss(A),mul(gauss(AJ),gauss(plus(I(2),scale(t,T))))),"t-scaled Schur determinant");
  }count++;
 }
}
console.log("exact hard/soft Schur, physical Woodbury, derivative and t-scaled fixtures",count);
