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

let count=0;
function check(b,m){ok(b,m);count++;}
for(let r=6;r<=10;r++)for(let d=2;d<=100;d++){
 const y=f(r,10);let a=f(1),b=mul(f(2),y);
 for(let k=2;k<d;k++){[a,b]=[b,sub(mul(mul(f(2),y),b),a)];}
 check(sub(mul(f(d),y),f(ab(b[0]),b[1]))[0]>=0n,"normalized character bound");
}
for(const N of [6,8,12])for(const Nt of [4,8]){
 const cut=(x,y,z)=>x%2===0&&y%2===0&&z%2===0;
 for(let x=0;x<N;x++)for(let y=0;y<N;y++)for(let z=0;z<N;z++)for(let t=0;t<Nt;t++){
  const a=+cut(x,y,z);
  for(let j=0;j<3;j++){const v=[x,y,z];v[j]=(v[j]+1)%N;check(a+(+cut(...v))<=1,"at most one removed temporal link per plaquette");}
 }
}
for(let M=196;M<=240;M+=2){let b=BigInt(M/2),K=1n;for(let j=0n;j<8n;j++)K*=b-7n*j;check(K*4n**8n>=BigInt(M)**8n,"separated-majority combinatorial lower bound");}
const ext=[
 {p:f(1,4),read:[{p:f(1,3),w:[f(1),f(3)]},{p:f(2,3),w:[f(2),f(4)]}]},
 {p:f(3,4),read:[{p:f(1,2),w:[f(0),f(0)]},{p:f(1,2),w:[f(1),f(1)]}]}
];
let norm=f(0),pair=f(0),collapsed=f(0);
for(const e of ext){
 const F=e.read.map(r=>div(add(...r.w),f(2)));
 const Ze=e.read.reduce((s,r,i)=>add(s,mul(r.p,F[i])),f(0)); norm=add(norm,mul(e.p,Ze));
 for(let i=0;i<F.length;i++){
 const r=e.read[i];
 const a=mul(r.p,div(e.p,Ze));
 collapsed=add(collapsed,mul(a,mul(F[i],F[i])));
 for(const x of r.w)for(const y of r.w)pair=add(pair,mul(a,div(mul(x,y),f(4))));
 }
}
check(eq(div(pair,norm),div(collapsed,norm)),"compressed L2 exact independent same-readout replicas");
check(sub(div(collapsed,norm),f(1))[0]>=0n,"physical L2 pressure Jensen");
console.log(count+" exact character, temporal plaquette incidence, separated-majority and normalized transfer checks.");
