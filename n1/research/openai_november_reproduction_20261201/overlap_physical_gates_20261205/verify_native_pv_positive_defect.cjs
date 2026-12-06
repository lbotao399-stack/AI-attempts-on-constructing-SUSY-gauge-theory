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



const sum=A=>A.reduce(add,f(0)), trace=A=>sum(A.map((r,i)=>r[i])), sq=x=>mul(x,x), ge=(a,b)=>sub(a,b)[0]>=0n;
let checks=0;
function check(a,m){ok(a,m);checks++;}
for(const a of [1,2,6])for(const b of [1,3])for(const j of [-3,-1,0,2])for(const delta of [f(1,7),f(1),f(2)]){
 const M=R([[a,j],[-j,b]]), Md=plus(M,scale(delta,I(2))),G=gauss(M,true),Gd=gauss(Md,true);
 const B=mm(tr(M),M),Bd=mm(tr(Md),Md),Bi=gauss(B,true),Bdi=gauss(Bd,true),K=minus(Bi,Bdi),T=mm(M,Gd),H=minus(I(2),mm(T,tr(T)));
 check(same(H,chain(M,K,tr(M))),"positive output defect identity");
 check(ge(K[0][0],f(0))&&ge(K[1][1],f(0))&&ge(gauss(K),f(0)),"positive inverse-square difference");
 for(const X of [R([[1],[-1]]),R([[3],[1]])])for(const Y of [R([[-1,1]]),R([[0,2]])]){
  const V=sc(X,Y),ret=trace(chain(K,tr(M),V)),hard=mul(delta,trace(mm(Bdi,V)));
  check(eq(sub(ret,hard),trace(mm(minus(G,Gd),V))),"exact native derivative and hard contact sign");
  const v=mul(trace(chain(tr(X),H,X)),trace(chain(Y,K,tr(Y))));
  check(ge(mul(f(9),v),sq(ret)),"two anchored defect Cauchy inequality");
 }
}
function sc(X,Y){return scale(f(3),mm(X,Y));}

console.log(checks+" exact nonnormal positive defect, hard contact and anchored pin tests.");
