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
const cz=(n,m)=>Array.from({length:n},()=>Array(m).fill(f(0)));
const Gidx=([i,j],a,D)=>{
 const d=f(1,1+a*a),u=f(a,1+a*a);
 D[i][i]=D[j][j]=d;D[i][j]=f(-u[0],u[1]);D[j][i]=u;
};
function schur(W){return minus(cut(W,[1,2],[1,2]),chain(cut(W,[1,2],[0]),gauss(cut(W,[0],[0]),true),cut(W,[0],[1,2])));}
function diag2(a,b){return [[f(a),f(0)],[f(0),f(b)]];}
const Q=R([[1,0,0],[0,0,1]]),Qt=tr(Q),U=cut(Q,[0,1],[0]);let k=0;
for(const a of [1,2])for(const b of [3,7,19])for(const q of [0,1,2]){
 const D=cz(6,6);Gidx([1,4],a,D);Gidx([2,5],b,D);
 const WP=R([[3,q,1],[q,4,1],[1,1,6]]),WM=R([[4,1,q],[1,5,-1],[q,-1,7]]);
 const W=merge(WP,cz(3,3),cz(3,3),WM);
 const WMsc=schur(WM),SP=schur(WP),K=mm(WMsc,gauss(plus(I(2),WMsc),true)),L=diag2(a,b);
 const B=plus(I(2),chain(L,K,tr(L))),WI=gauss(cut(WP,[0],[0]),true);
 const V=minus(cut(Q,[0,1],[1,2]),chain(U,WI,cut(WP,[0],[1,2]))),X=chain(U,WI,tr(U));
 const T=plus(X,chain(V,gauss(plus(gauss(B,true),SP),true),tr(V)));
 const Dt=gauss(plus(D,W),true),True=chain(Q,cut(Dt,[0,1,2],[0,1,2]),Qt);
 ok(same(T,True),"zero-fibre chiral Schur equals original operator");
 ok(psd(minus(plus(X,chain(V,B,tr(V))),T)),"first-grade majorant PSD");
 for(const m of [f(1,2),f(1,17)]){
  const Dm=plus(scale(m,I(6)),scale(sub(f(1),m),D)),G=gauss(Dm,true);
  const RP=cut(G,[0,1,2],[0,1,2]),RM=cut(G,[3,4,5],[3,4,5]),Lm=cut(G,[0,1,2],[3,4,5]);
  const Km=gauss(plus(gauss(WM,true),RM),true),AP=plus(RP,chain(Lm,Km,tr(Lm)));
  const F=gauss(plus(gauss(AP,true),WP),true),direct=cut(gauss(plus(Dm,W),true),[0,1,2],[0,1,2]);
  ok(same(F,direct),"massive actual chiral elimination");
 }k++;
}
console.log("exact chiral elimination, raw zero-fixture and first-grade PSD controls",k);
