import assert from 'node:assert/strict';
let checks=0;
const ok=x=>{assert.ok(x);checks++};
const eq=(a,b)=>{assert.equal(a,b);checks++};
const S=x=>x.reduce((a,b)=>a+b,0n);
const A=x=>x<0n?-x:x;
const max=(a,b)=>a>b?a:b;
const mn=(a,b)=>a<b?a:b;
let best=0,scale=0;
for(let f=0n;f<420n;f++){
 const ww=[1n,2n+f%3n,7n,8n+f%5n,5n], lam=[1n,4n,2n], w=S(ww), lsum=S(lam);
 const xx=ww.map((_,i)=>lam.map((_,j)=>(f*BigInt(i+3)+BigInt((j+1)*(i+9)+3*j*j))%31n-15n));
 const yy=ww.map((_,i)=>lam.map((_,j)=>f%7n===0n? (j%2===0?1n:-1n)*xx[i][j]*3n:(f*BigInt(i+7)+BigInt(i*i+5*j+9))%29n-14n));
 const cross=lam.map((_,j)=>S(ww.map((w,i)=>w*xx[i][j]*yy[i][j])));
 const eps=cross.map(v=>v>=0n?1n:-1n);
 const mass=x=>x.map(row=>S(lam.map((l,j)=>l*A(row[j]))));
 for(const [cn,cd] of [[1n,1n],[1n,3n],[7n,4n],[3n,1n]]){
  const X=xx.map(r=>r.map(v=>v*cd)),Y=yy.map(r=>r.map(v=>v*cn));
  const a=mass(X),b=mass(Y), za=S(ww.map((w,i)=>w*a[i])),zb=S(ww.map((w,i)=>w*b[i]));
  const R=S(ww.map((w,i)=>w*A(a[i]-b[i]))),tvNum=S(ww.map((w,i)=>w*A(a[i]*zb-b[i]*za)));
  ok(tvNum*max(za,zb)<=2n*za*zb*R);
  const resid=lam.map((_,j)=>S(ww.map((w,i)=>w*(X[i][j]-eps[j]*Y[i][j])**2n)));
  const alt=lam.map((_,j)=>S(ww.map((w,i)=>w*(X[i][j]+eps[j]*Y[i][j])**2n)));
  for(let j=0;j<lam.length;j++){ok(resid[j]<=alt[j]);if(resid[j]<alt[j])best++;}
  ok(R*R<=lsum*w*S(lam.map((l,j)=>l*resid[j])));
  for(const side of [X,Y])for(let j=0;j<lam.length;j++){
   const L1=S(ww.map((w,i)=>w*A(side[i][j])));
   const raw=S(ww.map((w,i)=>w*side[i][j]));
   const L2=S(ww.map((w,i)=>w*side[i][j]**2n));
   const L4=S(ww.map((w,i)=>w*side[i][j]**4n));
   ok(L1*L1*L4>=L2**3n);ok(L1>=A(raw));
  }
  if(f%7n===0n&&cn===1n&&cd===3n){eq(tvNum,0n);eq(S(resid),0n);scale++;}
 }
 // For rational reciprocal Wilson tilts k_i and 1/k_i, common scaled
 // inputs are X'=k_i L F1 and Y'=(L/k_i) F2, so the exact cross Gram
 // recovers the un-tilted same midpoint field.
 const kk=[1n,2n,3n,4n,6n],L=12n;
 for(let j=0;j<lam.length;j++){
  const c=S(ww.map((w,i)=>w*(kk[i]*L*xx[i][j])*((L/kk[i])*yy[i][j])));
  eq(c,L*L*cross[j]);
 }
}
ok(best>100);ok(scale>10);
// Exact stereographic geometry. v=(a,b,c)/m and r=1/B; compare
// |v_j/r|^deg <= (1+Y/r²)^d on the north patch; on the south patch
// compare the monomial both to the global coeff bound and scaled growth.
for(const B of [1n,2n,3n,7n,15n,31n])for(let i=-5n;i<=5n;i++)for(let j=-4n;j<=4n;j++)for(const k of [-4n,0n,3n,7n]){
 const m=6n, r2=i*i+j*j+k*k, den=m*m+r2, Ynum=2n*r2;
 const grow=den+Ynum*B*B;
 for(let d=1n;d<=7n;d++){
  const stats=[0n,1n,d,2n*d-1n,2n*d].filter(x=>x<=2n*d);
  for(const ell of stats){
   const M=max(A(i),max(A(j),A(k)));
   if(r2<=m*m)ok((M*B)**ell*den**d<=m**ell*grow**d);
   else ok(B**(2n*d)*den**d<=grow**d);
   ok(M**ell*m**(2n*d-ell)<=den**d);
  }
 }
}
// Gamma moment ratios in units where (2H)^{-1} is omitted; the finite
// binomial convolution keeps the expected order H^{-k}.
const choose=(n,k)=>{let c=1n;for(let j=1n;j<=k;j++)c=c*(n-j+1n)/j;return c;};
const gam=n=>{let c=1n;for(let i=0n;i<n;i++)c*=2n*i+3n;return c;};
for(let h=1n;h<=56n;h++)for(let d=0n;d<=8n;d++)for(let k=0n;k<=7n;k++){
 const u=[];for(let n=0n;n<=d;n++)u.push([n,choose(d,n)*gam(k+n)]);
 const actual=S(u.map(([n,c])=>c*(2n*h)**(d-n)*(1n+h)**n));
 const cap=S(u.map(([n,c])=>c*2n**d*h**d));
 ok(actual<=cap);
}
console.log({checks,best,scale});
