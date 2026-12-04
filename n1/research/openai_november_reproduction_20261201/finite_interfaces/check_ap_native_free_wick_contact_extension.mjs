import assert from "node:assert/strict";
let checks=0;
const eq=(a,b)=>{assert.deepEqual(a,b);checks++};
const ok=(x)=>{assert.ok(x);checks++};
const pc=x=>[0,1,2].reduce((u,i)=>u+((x>>i)&1),0);
function field(v,c,[cr,an]){
 const w=Array(8).fill(0n);
 for(let z=0;z<8;z++){
  const occ=(z>>c)&1, sign=(pc(z&((1<<c)-1))&1)?-1n:1n;
  w[z^(1<<c)]+=v[z]*sign*(occ?an:cr);
 }
 return w;
}
const basis=z=>Array.from({length:8},(_,i)=>BigInt(i===z));
for(let k=0;k<40;k++){
 const X=Array.from({length:3},(_,c)=>[BigInt(1+(k+2*c)%7),BigInt(2+(3*k+c)%5)]);
 const Y=Array.from({length:3},(_,c)=>[BigInt(3+(2*k+3*c)%7),BigInt(1+(k+c)%4)]);
 for(let bit=0;bit<8;bit++){
  let lhs=basis(bit);
  for(let c=2;c>=0;c--)lhs=field(lhs,c,Y[c]);
  for(let c=2;c>=0;c--)lhs=field(lhs,c,X[c]);
  lhs=lhs.map(a=>-a); // i^2
  let sum=0n;
  for(let I=0;I<8;I++){
   let coefficient=1n;
   for(let c=0;c<3;c++){
    const contraction=X[c][1]*Y[c][0];
    const originalNormal=(X[c][0]*Y[c][1]-contraction)*BigInt((bit>>c)&1);
    coefficient*=((I>>c)&1)?contraction:originalNormal;
   }
   sum+=coefficient;
  }
  eq(lhs,basis(bit).map(a=>a*sum));
 }
}
for(let E=0n;E<=20n;E++)for(let p=-5n;p<=5n;p++)for(let q=-5n;q<=5n;q++){
 eq((p-E)*(q+E),p*q+E*(p-q)-E*E);
}
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
const Q=(a,b=1n)=>{const g=gcd(a,b);return [a/g,b/g]};
const add=([a,b],[c,d])=>Q(a*d+b*c,b*d);
const neg=([a,b])=>[-a,b];
const mul=([a,b],[c,d])=>Q(a*c,b*d);
const pwr=(a,k)=>a**BigInt(k), factorial=k=>{let x=1n;for(let j=2;j<=k;j++)x*=BigInt(j);return x};
for(let u=1;u<=8;u++)for(let v=u+1;v<=10;v++)for(let M=2;M<=10;M++){
 const z=Q(BigInt(u),BigInt(v));
 const a=Q(1n,BigInt(M));
 for(let k=0;k<=10;k++){
  let power=Q(1n), actual=Q(0n);
  for(let r=1;r<=M;r++){power=mul(power,z);actual=add(actual,mul(power,Q(BigInt(r)**BigInt(k),BigInt(M)**BigInt(k+1))));}
  let second=0n;
  for(let r=1;r<=M;r++)second+=pwr(BigInt(r),k)*pwr(BigInt(u),r)*pwr(BigInt(v),M-r);
  eq(actual,Q(second,pwr(BigInt(v),M)*pwr(BigInt(M),k+1)));
 }
 // Check exact local support identity: arbitrary polynomial and first m jets.
 const co=Array.from({length:14},(_,j)=>BigInt((u+3*v+7*j)%13-6));
 for(const m of [2,4,5,7,8,10]){
  let bare=Q(0n),sub=Q(0n),ct=Q(0n);
  for(let r=1;r<=M;r++){
   const step=Q(BigInt(r),BigInt(M)), zp=Q(pwr(BigInt(u),r),pwr(BigInt(v),r));
   const weight=mul(a,zp);
   const ps=co.map((c,k)=>Q(c*pwr(step[0],k),pwr(step[1],k)));
   const full=ps.reduce(add,Q(0n)), jet=ps.slice(0,m+1).reduce(add,Q(0n));
   bare=add(bare,mul(weight,full));
   ct=add(ct,mul(weight,jet));
   sub=add(sub,mul(weight,add(full,neg(jet))));
  }
  eq(bare,add(sub,ct));
 }
}
for(let j=1;j<=3;j++)for(let b=0;b<=2;b++){
 const m=3*j+b-1;
 eq(b-(m+1)-1,-3*j-1);
 for(let k=0;k<=m;k++){
  eq(3*j+b-k-1,m-k);
  eq((m-k+1)-(m-k),1);
 }
 for(let k=0;k<=m;k++)for(let u=-3;u<=3;u++)for(let v=-3;v<=3;v++){
  let byTotal=Q(0n), separate=Q(0n);
  for(let h=0;h<=k;h++)for(let i=0;i<=h;i++){
   const b=Q(pwr(BigInt(u),i)*pwr(BigInt(v),h-i),factorial(i)*factorial(h-i));
   byTotal=add(byTotal,b);
  }
  for(let h=0;h<=k;h++)separate=add(separate,Q(pwr(BigInt(u+v),h),factorial(h)));
  eq(byTotal,separate);
 }
}
console.log(checks+" exact ordered-contact checks");
