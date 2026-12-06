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



const z=R([[0,0],[0,0]]),I2=I(2),sq=x=>mul(x,x),ge=(a,b)=>sub(a,b)[0]>=0n,trc=A=>A.reduce((s,row,i)=>add(s,row[i]),f(0));
const dp=(x,y)=>[[x,f(0)],[f(0),y]];
const pow=(x,k)=>k>=0?Array.from({length:k}).reduce(a=>mul(a,x),f(1)):div(f(1),pow(x,-k));
const fact=k=>Array.from({length:k},(_,i)=>i+1).reduce((a,b)=>a*b,1),choose=(n,k)=>fact(n)/(fact(k)*fact(n-k));
const q1=[[f(3,5),f(-4,5)],[f(4,5),f(3,5)]],q2=[[f(5,13),f(-12,13)],[f(12,13),f(5,13)]];
let n=0;function check(v,m){ok(v,m);n++;}
for(const a of [0,1,2])for(const b of [3,5])for(const tau of [f(1,8),f(1),f(2)]){
 const M=chain(q1,R([[a,0],[0,b]]),tr(q2)),B=mm(tr(M),M),L=mm(M,tr(M)),m=merge(scale(tau,I2),scale(f(-1),tr(M)),M,scale(tau,I2)),v=sq(tau);
 check(same(mm(tr(m),m),merge(plus(B,scale(v,I2)),z,z,plus(L,scale(v,I2)))),"ordered nonnormal doubled square");
 check(eq(gauss(m),gauss(plus(B,scale(v,I2)))),"exact positive normal-square determinant");
 if(a===0)continue;
 const V=R([[1,2],[-1,3]]),ph=chain(q2,R([[0,0],[0,1]]),tr(q2)),pl=chain(q1,R([[0,0],[0,1]]),tr(q1));
 for(let k=1;k<=7;k++){
  let S=z,prod=I2,val=f(1),x=f(a*a);
  for(let j=0;j<=k;j++){
   const Q=gauss(plus(B,scale(mul(f(j),v),I2)),true),c=(-1)**j*choose(k,j);
   S=plus(S,scale(f(c),Q));prod=mm(prod,Q);val=mul(val,pow(add(x,mul(f(j),v)),c));
  }
  check(same(S,scale(mul(f(fact(k)),pow(v,k)),prod)),"exact binomial resolvent");
  check(ge(f(1),val)&&ge(val,f(0)),"pointwise positive residual bound");
  check(eq(trc(chain(S,tr(M),pl,V,minus(I2,ph))),f(0))&&eq(trc(chain(S,tr(M),minus(I2,pl),V,ph)),f(0)),"nonnormal mixed spectral trace cancels");
  const H=chain(M,S,tr(M));let weights=[f(1),f(1)];
  for(let j=1;j<=k;j++)for(const [i,y] of [[0,a*a],[1,b*b]])weights[i]=mul(weights[i],div(mul(f(j),v),add(f(y),mul(f(j),v))));
  check(same(H,chain(q1,dp(...weights),tr(q1))),"actual output soft filter");
 }
}
console.log(n+" exact positive residual, doubled nonnormal block and zero mixed-order checks.");
