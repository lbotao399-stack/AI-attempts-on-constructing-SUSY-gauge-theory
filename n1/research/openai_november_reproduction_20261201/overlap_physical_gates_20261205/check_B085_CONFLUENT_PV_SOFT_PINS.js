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



const sq=x=>mul(x,x),ge=(a,b)=>sub(a,b)[0]>=0n, trace=A=>A.reduce((s,row,i)=>add(s,row[i]),f(0));
const dp=(a,b)=>[[a,f(0)],[f(0),b]],tp=(x,k)=>Array.from({length:k}).reduce(a=>mul(a,x),f(1));
const c1=[[f(3,5),f(-4,5)],[f(4,5),f(3,5)]],c2=[[f(5,13),f(-12,13)],[f(12,13),f(5,13)]];
let n=0;function C(x,m){ok(x,m);n++;}
for(const a of [1,2,4])for(const b of [3,5])for(const v of [f(1,10),f(1),f(2)])for(let k=1;k<=8;k++){
 const AA=div(tp(div(v,add(v,f(a*a))),k),f(a)), BB=div(tp(div(v,add(v,f(b*b))),k),f(b));
 for(const X of [R([[1,-2],[2,3]]),R([[0,1],[1,2]])])for(const Y of [R([[-1,1],[1,4]]),R([[1,0],[-1,1]])]){
  const E=R([[0,-1],[1,0]]);
  const out=trace(chain(c2,dp(AA,BB),tr(c1),X,E,Y));
  const J=trace(chain(tr(X),c1,dp(AA,BB),tr(c1),X)),K=trace(chain(Y,c2,dp(AA,BB),tr(c2),tr(Y)));
  C(ge(mul(J,K),sq(out)),"balanced nonnormal spectral pin Cauchy");
 }
}
console.log(n+" exact balanced inverse-singular nonnormal pin checks.");
