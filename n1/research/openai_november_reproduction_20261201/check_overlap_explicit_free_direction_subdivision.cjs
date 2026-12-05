// Exact free-symbol certificates on rational circle samples. Analytic uniform proof separate.
const assert=require('node:assert/strict');
const norm=([a,b])=>a*a+b*b, B=BigInt;
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], sub=([a,b],[c,d])=>[a-c,b-d], conj=([a,b])=>[a,-b];
let checks=0;
for(let a=-5;a<=5;a++)for(let b=1;b<=12;b++){
 const zD=B(a*a+b*b), zi=B(2*a*b), zr=B(b*b-a*a);
 for(let wI=0;wI<=610;wI++){
  if(![0,200,400,600].some(k=>Math.abs(k-wI)<=10))continue;
  const w=B(wI), wD=100n;
  for(let ti=0;ti<=8;ti++) {
   const t=B(ti), td=8n,D=td*td*wD*wD*zD;
   const A=[-D,0n], Bx=[t*w*D/(td*wD),0n],
         C=[(td*td-t*t)*w*w*D/(td*td*wD*wD)-zr*D/zD,-zi*D/zD];
   const det=sub(mul(A,C),mul(Bx,Bx));
   assert(det[0]===(zr*D*D/zD-w*w*D*D/(wD*wD))&&det[1]===zi*D*D/zD);checks++;
   const top=16n*(norm(A)+norm(Bx))-D*D,bot=16n*(norm(Bx)+norm(C))-D*D;
   const cc=mul(conj(Bx),C),aa=mul(conj(A),Bx);
   assert(top>0n&&bot>0n&&top*bot>256n*norm([aa[0]+cc[0],aa[1]+cc[1]]));checks++;
   const E=[(td-t)*w*w*D/(td*wD*wD)+t*w*D/(td*wD)-zr*D/zD,-zi*D/zD];
   assert(16n*norm(E)>D*D);checks++;
  }
 }
}
console.log({checks});
