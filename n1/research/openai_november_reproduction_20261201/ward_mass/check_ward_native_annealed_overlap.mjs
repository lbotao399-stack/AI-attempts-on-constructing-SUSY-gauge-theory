import assert from 'node:assert/strict';
const gcd=(a,b)=>b===0n?(a<0n?-a:a):gcd(b,a%b);
const F=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);const g=gcd(a,b);return [a/g,b/g]};
const add=(a,b)=>F(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),sub=(a,b)=>add(a,[-b[0],b[1]]),mul=(a,b)=>F(a[0]*b[0],a[1]*b[1]),div=(a,b)=>F(a[0]*b[1],a[1]*b[0]),le=(a,b)=>a[0]*b[1]<=b[0]*a[1],eq=(a,b)=>le(a,b)&&le(b,a),sum=x=>x.reduce(add,F(0)),one=F(1);
let n=0;const ck=x=>{assert(x);n++};
for(let a=5;a<=8;a++)for(let b=a;b<=a+2;b++)for(let c=b;c<=b+2;c++)for(let K=1;K<=5;K++)for(const r of [F(0),F(1,8),F(1,4),one]){
 const w=[a,b,c].map(BigInt),u=[2n,3n,4n],M=F(c,a),A=mul(r,mul(M,M));
 const Z=k=>w.reduce((s,x,j)=>s+u[j]*x**BigInt(k),0n);
 const mu=i=>w.map((x,j)=>F(u[j]*x**BigInt(i),Z(i)));
 let density=w.map(()=>one),over=one,sumDelta=F(0);
 for(let i=1;i<=K;i++){
  const m=mu(i),old=mu(i-1), l=w.map((x,j)=>div(m[j],old[j]));
  const weighted=density.map((x,j)=>mul(x,l[j]));
  const mm=sum(m.map((x,j)=>mul(x,weighted[j]))),cc=sum(m.map((x,j)=>mul(x,l[j])));
  density=weighted.map(x=>add(mul(r,x),mul(sub(one,r),mm)));
  ck(eq(cc,F(Z(i+1)*Z(i-1),Z(i)**2n))&&le(one,cc)&&le(cc,M));
  over=mul(over,cc);sumDelta=add(sumDelta,sub(cc,one));
 }
 ck(eq(over,F(Z(K+1)*Z(0),Z(K)*Z(1)))&&le(over,M));
 const E=sum(mu(K).map((x,j)=>mul(x,density[j])));
 if(eq(r,F(0)))ck(eq(E,over));
 if(eq(r,one))ck(eq(E,F(Z(2*K)*Z(0),Z(K)**2n)));
 if(!le(one,A)){
  const x=mul(div(add(one,A),sub(one,A)),sumDelta);let coeff=one,y=one;
  for(let j=1;j<=5;j++){coeff=div(mul(coeff,x),F(j));y=add(y,coeff);}
  ck(le(E,y)); // strictly stronger than the asserted exponential bound in these tests.
 }
}
console.log(n+' exact annealing overlaps and incomplete-refresh bounds');
