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



const d=a=>a.map((v,i)=>a.map((_,j)=>i===j?v:f(0))), trace=A=>A.reduce((a,r,i)=>add(a,r[i]),f(0));
let n=0;function check(b,m){ok(b,m);n++;}
for(const k of [1,2,3])for(const eps of [f(1,100),f(1,7),f(1)]){
 const I3=I(3),F=d([f(1),f(1,3),f(1,2)]), M=plus(R([[3,1,1],[-1,3,k],[-1,-k,2]]),scale(eps,I3)),B=scale(f(1,10),R([[0,1,-1],[-1,1,1],[1,-1,0]]));
 const H=gauss(M,true),C=chain(F,H,F),Ms=plus(M,chain(F,B,F)),Hs=gauss(Ms,true),U=gauss(plus(I3,mm(B,C)),true),V=gauss(plus(I3,mm(C,B)),true);
 check(same(mm(Hs,F),chain(H,F,U)),"right weighted Dyson order");
 check(same(mm(F,Hs),chain(V,F,H)),"left weighted Dyson order");
 check(same(chain(F,Hs,F),mm(C,U)),"pin compressed Dyson");
 const Y=R([[1,0,0],[1,1,0],[1,-1,2]]),W=mm(Y,tr(Y)),G=gauss(plus(Ms,W),true),K=gauss(plus(I3,chain(tr(Y),Hs,Y)),true);
 check(same(G,minus(Hs,chain(Hs,Y,K,tr(Y),Hs))),"positive nonlocal W exact Woodbury");
 check(same(chain(F,G,F),minus(chain(F,Hs,F),chain(F,Hs,Y,K,tr(Y),Hs,F))),"positive W compressed pin");
 const X=R([[1,0],[0,0],[0,1]]),Yp=tr(X),E=R([[2,1],[-1,1]]),P=chain(F,X,E,Yp,F);
 const other=R([[0,0,1],[1,0,0],[0,1,0]]);
 check(eq(trace(mm(G,P)),trace(chain(E,Yp,F,G,F,X))),"actual local first trace as compressed pin");
 check(eq(trace(chain(G,P,G,other,P)),trace(chain(E,Yp,F,G,other,F,X,E,Yp,F,G,F,X))),"ordered mixed Hessian trace");
}
console.log(n+" exact weighted Dyson, positive mass and native pin order checks.");
