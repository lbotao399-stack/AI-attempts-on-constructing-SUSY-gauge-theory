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
let n=0;function check(v,m){ok(v,m);n++;}
const J=R([[0,-1],[1,0]]), B=f(1);
for(const dd of [f(1,3),f(1,10),f(1,30),f(1,100),f(1,300)]){
 const ad=sq(add(B,dd)),t=div(mul(f(2),dd),add(B,dd));
 const D=scale(div(B,add(B,sq(t))),plus(scale(sq(t),I(2)),scale(t,J)));
 check(same(scale(f(1,2),plus(D,tr(D))),mm(tr(D),D)),"normal GW plane exact");
 const rad=add(sq(dd),mul(ad,sq(t)));
 check(eq(gauss(plus(D,scale(dd,I(2)))),div(rad,add(B,sq(t)))),"actual positive shifted determinant");
 const deriv2=div(mul(mul(f(2),ad),sub(sq(dd),mul(ad,sq(t)))),sq(rad));
 check(eq(deriv2,div(mul(f(-6),ad),mul(f(25),sq(dd)))),"sharp negative Hessian order");
}
for(let i=1;i<=12;i++)for(let j=0;j<=12;j++){
 const a=f(j,12),theta=f(i,16),F=div(sub(B,theta),sub(B,mul(theta,a)));
 check(ge(sub(B,mul(theta,sub(B,a))),F),"noncentral self-convolution minorization inequality");
}
console.log(n+" exact noncentral Fourier and normal overlap Hessian checks.");
