import assert from 'node:assert/strict';
let checks=0;const ok=x=>{assert(x);checks++;},eq=(x,y)=>{assert.deepStrictEqual(x,y);checks++;};
// Uniform band/dimension margins from 25/8<pi<22/7.
ok(195*8<64*25);
ok((64*22)**2+49<210**2*49);
ok(3*(4*22)**2+49<25**2*49);
ok(110<195-50&&210+50<700&&3*210<700);
ok(112*210<25000);
ok(30*30*4>2400);
const pop=n=>{let x=0;for(;n;n>>=1)x+=n&1;return x};
const bit=(n,k)=>(n>>k)&1;
const choose=(n,k)=>{let c=1n;for(let j=1;j<=k;j++)c=c*BigInt(n+1-j)/BigInt(j);return c};
for(let M=2;M<=14;M+=2){
 const sel=Array.from({length:1<<M},(_,j)=>j).filter(x=>pop(x)===M/2);
 eq(BigInt(sel.length),choose(M,M/2));
 for(let j of sel){ok(pop(((1<<M)-1)^j)===M/2);}
 for(let d=-8n;d<=8n;d++){
  let z=0n,sq=0n;
  for(let j of sel){let a=BigInt(2*bit(j,0)-1);z+=a;sq+=(a+d)**2n;}
  eq(z,0n);eq(sq,BigInt(sel.length)*(1n+d*d));
 }
}
const C=(r=0n,i=0n)=>[r,i], add=([a,b],[c,d])=>C(a+c,b+d), neg=([a,b])=>C(-a,-b),
 mul=([a,b],[c,d])=>C(a*c-b*d,a*d+b*c);
const D=8, matrix=f=>Array.from({length:D},(_,i)=>Array.from({length:D},(_,j)=>f(i,j)));
const MM=(A,B)=>matrix((i,j)=>A[i].reduce((s,t,k)=>add(s,mul(t,B[k][j])),C()));
const plus=(A,B)=>matrix((i,j)=>add(A[i][j],B[i][j]));
const minus=(A,B)=>matrix((i,j)=>add(A[i][j],neg(B[i][j])));
const tr=(A)=>A.reduce((s,a,k)=>add(s,a[k]),C());
const gam=k=>matrix((i,j)=>i===(j^(1<<k))?C((-1n)**BigInt(pop(j&((1<<k)-1)))):C());
const ac=k=>matrix((i,j)=>!bit(j,k)&&i===(j^(1<<k))?C((-1n)**BigInt(pop(j&((1<<k)-1)))):C());
const a=k=>matrix((i,j)=>ac(k)[j][i]);
const P=matrix((i,j)=>i===j&&(j===0||j===7)?C(1n):C());
const I=matrix((i,j)=>i===j?C(1n):C());
const ip=A=>matrix((i,j)=>mul(C(0n,1n),A[i][j]));
const U=ip(MM(MM(gam(0),gam(1)),gam(2)));
eq(MM(U,U),I);
eq(MM(U,P),MM(P,U));eq(tr(P),C(2n));
for(let k=0;k<3;k++)for(let j=k+1;j<3;j++){
 const J=minus(MM(ac(k),a(j)),MM(ac(j),a(k)));
 eq(MM(U,J),MM(J,U));
 eq(MM(J,P),matrix(()=>C()));
}
for(let i=0;i<D;i++)for(let j=0;j<D;j++){
 const x=U[i][j];
 if(x[0]||x[1]){
  eq(i,7-j);ok([1,3].includes(Math.abs(pop(i)-pop(j))));
 }
}
eq(tr(MM(MM(P,U),U)),C(2n));
console.log(checks+' exact flat toron residual Gauss spectral checks');
