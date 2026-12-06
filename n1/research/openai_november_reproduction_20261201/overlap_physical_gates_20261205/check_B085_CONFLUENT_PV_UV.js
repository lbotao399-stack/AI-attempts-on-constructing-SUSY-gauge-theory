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



const z=R([[0,0],[0,0]]),I2=I(2),sq=x=>mul(x,x),ge=(a,b)=>sub(a,b)[0]>=0n;
const dp=(x,y)=>[[x,f(0)],[f(0),y]];
const pow=(A,k)=>Array.from({length:k}).reduce(X=>mm(X,A),I(A.length));
const cut=(A)=>A.slice(0,2).map(r=>r.slice(0,2));
const c1=[[f(3,5),f(-4,5)],[f(4,5),f(3,5)]],c2=[[f(5,13),f(-12,13)],[f(12,13),f(5,13)]];
let n=0;function check(x,m){ok(x,m);n++;}
for(const a of [1,2,4])for(const b of [3,5])for(const t of [f(1,8),f(1),f(2)]){
 const M=chain(c1,R([[a,0],[0,b]]),tr(c2)),V=R([[1,2],[-1,4]]),W=R([[2,0],[1,-1]]),B=mm(tr(M),M),Bp=plus(mm(tr(V),M),mm(tr(M),V)),Bpp=plus(plus(mm(tr(W),M),mm(tr(M),W)),scale(f(2),mm(tr(V),V)));
 const v=sq(t),R0=gauss(plus(B,scale(v,I2)),true),q=scale(v,R0),Dt=merge(scale(t,I2),scale(f(-1),tr(M)),M,scale(t,I2)),A=gauss(Dt,true);
 const T1=merge(z,scale(f(-1),tr(V)),V,z),T2=merge(z,scale(f(-1),tr(W)),W,z);
 check(same(q,scale(t,cut(A))),"exact doubled q compression");
 check(same(scale(f(-1n*v[0],v[1]),chain(R0,Bp,R0)),scale(f(-1n*t[0],t[1]),cut(chain(A,T1,A)))),"exact q prime");
 const dr=scale(v,minus(scale(f(2),chain(R0,Bp,R0,Bp,R0)),chain(R0,Bpp,R0))),da=scale(t,cut(minus(scale(f(2),chain(A,T1,A,T1,A)),chain(A,T2,A))));
 check(same(dr,da),"exact q double prime");
 let hard=R0;
 for(let k=1;k<=11;k++){
  const Sk=chain(gauss(B,true),pow(q,k)), S2=minus(gauss(B,true),hard);
  check(same(Sk,S2),"finite harmonic exact soft counterpart");
  const r=div(v,add(v,f(Math.min(a*a,b*b)))),S=chain(Sk,tr(M));
  const L=chain(M,Sk,tr(M)),W0=chain(c1,dp(div(v,add(v,f(a*a))),div(v,add(v,f(b*b)))),tr(c1));
  check(same(L,pow(W0,k)),"true positive output filter");
  check(ge(f(1),r),"bounded repeated filter");
  hard=plus(hard,mm(R0,pow(q,k)));
 }
}
console.log(n+" exact confluent finite power, nonnormal doubled jets, and bounded spectral filter checks.");
