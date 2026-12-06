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



const sq=x=>mul(x,x),ge=(a,b)=>sub(a,b)[0]>=0n,kron=(A,B)=>A.flatMap(r=>B.map(s=>r.flatMap(x=>s.map(y=>mul(x,y)))));
const sum=a=>a.reduce(add,f(0)), trace=A=>sum(A.map((r,i)=>r[i])), pow=(x,n)=>Array.from({length:n}).reduce(a=>mul(a,x),f(1));
const d=(a,b)=>[[a,f(0)],[f(0),b]], z=f(1,100),eu=f(2),gamma=f(1,32);
const prim=f(13,85),q=f(84,85),high=f(4,5),hq=f(3,5);
const Tk=d(f(1),eu),I2=I(2),Q0=R([[0,0],[0,1]]);
let checks=0;function check(x,m){ok(x,m);checks++;}
const mk=(a,b)=>[[sq(b),mul(a,b)],[mul(a,b),sq(a)]];
function PSD2(A){return ge(A[0][0],f(0))&&ge(A[1][1],f(0))&&ge(gauss(A),f(0));}
const bracket=add(add(add(f(1),mul(sub(eu,f(1)),gamma)),mul(mul(f(2),z),eu)),mul(sq(z),eu));
const pk=mk(prim,q), ph=mk(high,hq);
function K(P){return plus(P,scale(z,minus(I2,P)));}
check(same(mm(pk,pk),pk)&&eq(trace(mm(pk,Q0)),sq(prim)),"normalized proxy low-gate probability");
check(ge(gamma,sq(prim)),"low gate branch");
check(PSD2(minus(scale(bracket,I2),chain(K(pk),Tk,K(pk)))),"exact low-proxy Chernoff block norm");
check(PSD2(minus(scale(eu,I2),chain(K(ph),Tk,K(ph)))),"exact high-proxy Chernoff block norm");
for(const first of [pk,ph])for(const second of [pk,ph]){
 const V1=kron(K(first),I2),V2=kron(I2,K(second)),T1=kron(Tk,I2),T2=kron(I2,Tk);
 check(same(chain(V1,V2,T1,T2,V1,V2),chain(V1,T1,V1,V2,T2,V2)),"product sandwich order");
 const D0=kron(first,second),D1=plus(kron(first,minus(I2,second)),kron(minus(I2,first),second));
 const y=R([[1],[-2],[3],[-5]]),h=mm(plus(D0,D1),y),Kh=chain(gauss(mm(V1,V2),true),h);
 check(ge(mul(pow(z,0),trace(mm(tr(h),h))),mul(sq(z),trace(mm(tr(Kh),Kh)))),"joint inverse degree cutoff");
}
for(const N of [12,17,30,31,50,71])for(let L=2;L<=Math.floor(N/4);L++){
 const n=Math.floor(N/L),counts=Array(N).fill(0),stats=[];
 for(let off=0;off<N;off++){
  const ix=Array.from({length:n},(_,j)=>(off+j*L)%N);
  ix.forEach(q=>counts[q]++);
  const desc=ix.slice().sort((a,b)=>a-b);for(let j=0;j<n;j++){
   const dist=(desc[(j+1)%n]+N-desc[j])%N; check(dist>=L,"cyclic thinning preserves wrap spacing");
  }
  stats.push(ix.filter(x=>x<Math.ceil(N/8)).length);
 }
 check(counts.every(v=>v===n),"uniform thinning inclusion exact");
 check(stats.reduce((a,b)=>a+b,0)===n*Math.ceil(N/8),"fixed clustered bad profile first moment");
}
console.log(checks+" exact gate, product-compression, and clustered cyclic-thinning checks.");
