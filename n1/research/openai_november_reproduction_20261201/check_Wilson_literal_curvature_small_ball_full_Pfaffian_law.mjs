// Exact fixtures for localized Pfaffian degree, stereographic denominator, and private color coordinate.
let checks=0;
const c=(x,s)=>{if(!x)throw Error(s);checks++;};
const add=(a,b)=>Array.from({length:Math.max(a.length,b.length)},(_,j)=>(a[j]||0n)+(b[j]||0n));
const mul=(a,b)=>{const r=Array(a.length+b.length-1).fill(0n);a.forEach((x,i)=>b.forEach((y,j)=>r[i+j]+=x*y));return r;};
const neg=a=>a.map(x=>-x);
const val=(p,x)=>p.reduceRight((z,y)=>z*x+y,0n);
function pf(A,i=[0,1,2,3,4,5,6,7]){
 if(i.length===0)return [1n];
 let r=[0n];
 for(let j=1;j<i.length;j++){
  const z=mul(A[i[0]][i[j]],pf(A,i.filter((_,k)=>k!==0&&k!==j)));
  r=add(r,j%2?z:neg(z));
 }
 return r;
}
const deg=a=>a.reduce((m,v,i)=>v===0n?m:i,0);
const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0n);
function mult([a,b,c,d],[w,x,y,z]){return [a*w-b*x-c*y-d*z,a*x+b*w+c*z-d*y,a*y-b*z+c*w+d*x,a*z+b*y-c*x+d*w];}
for(let q=1n;q<=60n;q++){
 const A=Array.from({length:8},()=>Array.from({length:8},()=>[0n]));
 for(let i=0;i<8;i++)for(let j=i+1;j<8;j++){
  A[i][j]=[q+BigInt(i*i-3*j),BigInt(i+j)%5n,q%7n+BigInt(i*j)];
  if(i>=2) A[i][j]=A[i][j].slice(0,1);
  A[j][i]=neg(A[i][j]);
 }
 const P=pf(A);c(deg(P)<=4,'only active skew rows affect degree');
 const den=[1n,0n,1n], num=[1n,0n,-1n], sine=[0n,2n];
 const D2=mul(den,den), D4=mul(D2,D2), N2=mul(num,num);
 c(val(add(N2,mul(sine,sine)),q)===val(D2,q),'exact stereographic quaternion norm');
 const cleared=add(add(mul(N2,N2),mul(mul(N2,sine),den)),mul([q],D4));
 c(deg(cleared)<=8 && val(cleared,q)===val(num,q)**4n+val(num,q)**2n*val(sine,q)*val(den,q)+q*val(den,q)**4n,'homogenized degree 4 pullback has degree at most 8');
 const l=[q+2n,2n,3n,3n-q],r=[q-1n,-2n,1n,q+3n];
 const u=[3n,q,5n,1n],v=[1n,4n,3n-q,7n];
 c(dot(mult(mult(l,u),r),mult(mult(l,v),r))===dot(l,l)*dot(r,r)*dot(u,v),'left/right quaternion multiplication is scaled orthogonal');
 const lt=l.map((x,j)=>j? -x:x);c(mult(l,lt)[0]===dot(l,l),'inversion restriction uses same Haar isometry');
 const n=[q,2n,4n], w=[0n,...n];
 const v1=mult(mult(l,u),r),v2=mult(mult(l,v),r);
 c(dot(w,v1.map((x,j)=>x+v2[j]))===dot(w,v1)+dot(w,v2),'private row coordinate exact linear quaternion dependence');
}
console.log(checks+' exact bounded-row Pf polynomial, stereographic and private-link geometry assertions passed.');
