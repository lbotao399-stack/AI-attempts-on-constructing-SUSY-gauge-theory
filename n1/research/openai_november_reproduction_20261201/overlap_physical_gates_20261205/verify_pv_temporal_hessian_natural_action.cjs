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



const sq=x=>mul(x,x),trace=A=>A.reduce((a,r,i)=>add(a,r[i]),f(0)),hs=A=>A.flat().map(sq).reduce(add,f(0)),ge=(a,b)=>sub(a,b)[0]>=0n;
const P=R([[1,0],[0,0]]),Q=R([[0,0],[0,1]]);
let n=0;function check(b,m){ok(b,m);n++;}
for(const a of [1,2,4])for(const b of [1,3])for(const j of [-3,0,2])for(const d of [f(1,5),f(1),f(2)]){
 const M=R([[a,j],[-j,b]]),Md=plus(M,scale(d,I(2))),G=gauss(Md,true),B=mm(M,tr(M)),Bd=mm(Md,tr(Md)),R0=gauss(plus(B,scale(sq(d),I(2))),true),inv=gauss(Bd,true),E=minus(R0,inv),U=R([[2,1],[1,3]]);
 check(same(inv,mm(tr(G),G)),"left singular orientation");
 check(ge(E[0][0],f(0))&&ge(E[1][1],f(0))&&ge(gauss(E),f(0)),"positive hard resolvent comparison");
 check(eq(sub(trace(chain(U,U,R0,R0)),trace(chain(U,R0,U,R0))),mul(f(1,2),hs(minus(mm(U,R0),mm(R0,U))))),"critical potential commutator trace bound exact");
 const L=chain(G,R0,U);
 check(eq(add(hs(mm(L,P)),hs(mm(L,Q))),hs(L)),"exact pin frame sum");
}
console.log(n+" exact nonnormal hard Hessian frame and positive-potential counting identities.");
