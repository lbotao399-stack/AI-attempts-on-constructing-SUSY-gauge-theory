import assert from 'node:assert/strict';
// Exact absolute-reference lift and two-history covariance fixture.
// Masses are integer multiples of a common fixed scale; equations are
// homogenized and checked in integers, without a floating-point division.
let checks=0;
const eq=(a,b)=>{assert.equal(a,b);checks++};
for(let t=1n;t<=384n;t++){
 const n=4,A=[],C=[],F=[];
 for(let i=0;i<n;i++){let j=BigInt(i);A.push(300n+(t*(j+5n))%23n);C.push(302n+(t*(j+3n))%37n);F.push([t+j,-t*j-12n,j*j-13n]);}
 const sum=v=>v.reduce((a,b)=>a+b,0n);
 const a=sum(A),c=sum(C),I=Array.from({length:3},(_,k)=>sum(F.map(v=>v[k])));
 const common=A.reduce((m,x)=>m*x,1n),varNumer=sum(A.map((x,i)=>(a*C[i]-c*x)**2n*(common/x)));
 const Delta=A.map((x,i)=>x-C[i]),W=sum(A.map((x,i)=>Delta[i]**2n*(common/x)));
 eq(varNumer,a*a*W-a*common*sum(Delta)**2n);
 for(let k=0;k<3;k++){
  let g=F.map((v,i)=>v[k]*c-I[k]*C[i]);
  eq(sum(g),0n);
  eq(sum(C.map(v=>I[k]*v)),I[k]*c);
  for(let q=0;q<3;q++){
   const j=I[k]*I[q]-2n*I[1]*I[2],den=a*c*c*common;
   const v2=sum(A.flatMap((x,i)=>A.map((y,l)=>(a*a*C[i]*C[l]-c*c*x*y)**2n*(common/x)*(common/y))));
   eq(j*j*v2,j*j*(2n*varNumer*den+varNumer**2n));
  }
 }
}
console.log({checks});
