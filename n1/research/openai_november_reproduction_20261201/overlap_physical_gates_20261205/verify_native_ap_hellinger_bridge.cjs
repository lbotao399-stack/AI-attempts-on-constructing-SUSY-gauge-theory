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

const sq=x=>mul(x,x),ge=(a,b)=>sub(a,b)[0]>=0n;
const hs=A=>A.flat().map(sq).reduce(add,f(0));
const kron=(A,B)=>A.flatMap(r=>B.map(s=>r.flatMap(x=>s.map(y=>mul(x,y)))));
const dg=(a,b)=>[[a,f(0)],[f(0),b]],q0=R([[0,0],[0,1]]);
let checks=0;function check(a,b){ok(a,b);checks++;}
for(const [a,b] of [[f(3,5),f(4,5)],[f(5,13),f(12,13)],[f(8,17),f(15,17)],[f(1),f(0)]])for(const z of [f(1,4),f(1,2),f(9,10)])for(let v=-5;v<=5;v++)for(let w=-5;w<=5;w++){
 const T=[[a,sub(f(0),b)],[b,a]],K=dg(f(1),z),x=R([[v],[w]]),s=add(hs(mm(q0,x)),hs(chain(q0,T,K,x)));
 check(eq(sub(hs(x),hs(chain(K,T,K,x))),mul(sub(f(1),sq(z)),s)),"exact norm loss");
 check(ge(s,div(mul(sq(b),hs(x)),f(16))),"P/Q loss");
}
const m1=R([[0,-1],[1,0]]),m2=R([[1,0],[0,-1]]),m3=R([[0,1],[1,0]]);
const P=[[f(1,2),f(1,2)],[f(1,2),f(1,2)]],Q=minus(I(2),P),P0=R([[1,0],[0,0]]),P1=R([[0,0],[0,1]]);
check(!same(mm(m1,m2),mm(m2,m1)),"noncommuting endpoint ordering");
for(const z of [f(1,3),f(1,2),f(2,3)]){
 const K=plus(P,scale(z,Q)),K1=kron(kron(K,I(2)),I(2)),K2=kron(kron(I(2),K),I(2));
 const T1=plus(kron(kron(P0,I(2)),m1),kron(kron(P1,I(2)),m2));
 const T2=plus(kron(kron(I(2),P0),m2),kron(kron(I(2),P1),m3));
 check(same(chain(K1,K2,T1,T2,K1,K2),chain(K1,T1,K1,K2,T2,K2)),"nonabelian ordered sandwich");
 const low=minus(I(8),kron(kron(Q,Q),I(2))),ap=mm(low,gauss(mm(K1,K2),true));
 for(const [B,u] of [[kron(kron(P,P),I(2)),f(1)],[kron(kron(Q,P),I(2)),div(f(1),z)],[kron(kron(P,Q),I(2)),div(f(1),z)],[kron(kron(Q,Q),I(2)),f(0)]])
  check(same(mm(ap,B),scale(u,B)),"degree inverse");
}
for(let k=2;k<=4;k++){
 const n=2**k, h=R(Array.from({length:n},(_,i)=>[1+((i*i+3*i)%7)]));
 let eta=f(0),D=f(0),seed=f(0),rep=f(0);
 for(let i=0;i<n;i++){
  let J=R([[1]]),s=0;
  for(let t=0;t<k;t++){const a=(i>>t)&1;J=kron(J,a?Q:P);s+=a;rep=add(rep,div(sq(sub(h[i][0],h[i^(1<<t)][0])),f(4)));}
  const mass=hs(mm(J,h));seed=add(seed,mass);if(s>=2)eta=add(eta,mass);D=add(D,mul(f(s),mass));
 }
 check(eq(seed,hs(h))&&eq(D,rep),"exact replica influence");
 check(ge(D,mul(f(2),eta)),"high degree Hellinger influence bound");
}
console.log(checks+" exact square-root likelihood, nonabelian sandwich and temporal influence checks.");
