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


const sq=x=>mul(x,x),gt=(a,b)=>sub(a,b)[0]>0n,ge=(a,b)=>sub(a,b)[0]>=0n;
let count=0;
function check(v,m){ok(v,m);count++;}
const p=[f(1,12),f(1,6),f(1,4),f(1,2)];
for(let mask=1;mask<16;mask++)for(let z=1;z<6;z++){
 const w=p.map((_,j)=>f((mask&(1<<j))?z+j:0));let Z=f(0),a=f(0),b=f(0);
 for(let i=0;i<4;i++){
  Z=add(Z,mul(p[i],sq(w[i])));
  for(let j=0;j<4;j++)if(((mask>>i)&1)!==((mask>>j)&1)){
   a=add(a,mul(mul(p[i],p[j]),sq(sub(w[i],w[j]))));
   if((mask>>i)&1)b=add(b,mul(mul(p[i],p[j]),sq(w[i])));
  }
 }
 check(eq(div(a,mul(f(2),Z)),div(b,Z)),"exact normalized reversible shell exit");
}
function circle(t){const a=sq(t);return[div(sub(f(1),a),add(f(1),a)),div(mul(f(2),t),add(f(1),a))];}
const dot=(a,b)=>a.map((x,i)=>mul(x,b[i])).reduce(add,f(0));
for(let k=-5;k<=5;k++)for(let j=-5;j<=5;j++){
 const u=circle(f(0)),s1=circle(f(k,60)),s2=circle(f(j,60)),cap=dot(u,circle(f(1,12)));
 const S=s1.map((x,i)=>add(x,s2[i])),dotus=dot(u,S);
 check(ge(dot(u,s1),cap)&&ge(dot(u,s2),cap),"targets in exact circle cap");
 check(gt(dotus,f(0))&&ge(sq(dotus),mul(sq(cap),dot(S,S))),"normalized staple direction stays in cap");
}
console.log(count+" exact reversible exit and staple geometry checks.");
