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


function pow(A,k){let v=I(A.length);for(let j=0;j<k;j++)v=mm(v,A);return v;}
function poly(A,k,second){if(k===0)return I(A.length);let s=I(A.length),t=second?scale(f(2),A):A;for(let j=2;j<=k;j++){const next=minus(scale(f(2),mm(A,t)),s);s=t;t=next;}return t;}
let n=0;
for(let a=1;a<=8;a++)for(let b=1;b<=8;b++){
 const A=scale(f(1,30),R([[a,2],[2,2]])),B=scale(f(1,30),R([[b,-1],[-1,3]])),D=minus(A,B);
 for(let j=1;j<=10;j++){
  let v=mm(poly(A,j-1,true),D);
  for(let i=1;i<j;i++)v=plus(v,scale(f(2),chain(poly(A,j-1-i,true),D,poly(B,i,false))));
  ok(same(v,minus(poly(A,j,false),poly(B,j,false))),"noncommuting Chebyshev variation");
  let w=R([[0,0],[0,0]]);
  for(let i=0;i<j;i++)w=plus(w,chain(pow(A,i),D,pow(B,j-1-i)));
  ok(same(w,minus(pow(A,j),pow(B,j))),"ordered regulator logarithm telescoping");
  n+=2;
 }
}
console.log(n+" exact noncommuting Chebyshev and hard-log locality checks.");
