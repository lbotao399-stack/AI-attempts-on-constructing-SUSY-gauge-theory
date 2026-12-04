
const q=(a,b=1)=>[BigInt(a),BigInt(b)];
const gcd=(a,b)=>b===0n?(a<0n?-a:a):gcd(b,a%b);
const r=(a,b)=>{const g=gcd(a,b);return [a/g,b/g]};
const add=([a,b],[c,d])=>r(a*d+c*b,b*d), sub=([a,b],[c,d])=>r(a*d-c*b,b*d), mul=([a,b],[c,d])=>r(a*c,b*d), div=([a,b],[c,d])=>r(a*d,b*c);
const lt=([a,b],[c,d])=>a*d<c*b, pow=([a,b],n)=>[a**BigInt(n),b**BigInt(n)];
const t=q(5,7);
let l=q(0);for(let k=0;k<20;k++) l=add(l,div(pow(t,2*k+1),q(2*k+1)));
const u=mul(q(16),add(l,div(pow(t,41),mul(q(41),sub(q(1),pow(t,2))))));l=mul(l,q(16));
if(!lt(q(143,10),l)||!lt(u,q(15)))throw Error("native beta interval");
const rho=q(1,479);
if(!lt(q(1,480),sub(rho,div(pow(rho,3),q(6)))))throw Error("native cap radius");
const cap=mul(q(2,9),mul(pow(rho,3),add(q(1),q(1,36**4))));
const powers=new Map([[1,q(16,10**8)],[4,q(27,10**8)],[8,q(15,10**7)],[12,q(21,10**6)],[16,q(7,10**4)],[20,q(51,1000)]]);
const b=q(143,20);
for(const [d,e] of powers){
 for(let i=1;i<=d;i++){
  let fac=1n;for(let j=2;j<=i;j++)fac*=BigInt(j);
  let v=div(pow(b,i),q(fac)),sum=q(0);
  for(let j=0;j<24;j++){sum=add(sum,v);v=mul(v,div(pow(b,2),q((j+1)*(i+j+1))))}
  const lam=mul(q(2,15*36**4),sum);
  if(!lt(cap,mul(e,lam)))throw Error("projected gap bound fails in band "+d+" mode "+i);
 }
 console.log(d,"relative good cap <",String(e[0])+"/"+String(e[1]));
}
