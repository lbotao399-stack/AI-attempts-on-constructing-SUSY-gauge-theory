import assert from 'node:assert/strict';
let n=0;const ok=x=>{assert(x);n++};
const gcd=(a,b)=>a===0n?b<0n?-b:b:gcd(b%a,a);
const q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);const g=gcd(a,b);return [a/g,b/g]};
const add=([a,b],[c,d])=>q(a*d+b*c,b*d),mul=([a,b],[c,d])=>q(a*c,b*d);
const neg=([a,b])=>[-a,b],sub=(a,b)=>add(a,neg(b)),div=([a,b],[c,d])=>c<0n?q(-a*d,-b*c):q(a*d,b*c);
const pow=([a,b],k)=>q(a**BigInt(k),b**BigInt(k));
const le=([a,b],[c,d])=>a*d<=b*c, eq=(a,b)=>{ok(le(a,b)&&le(b,a));};
const sum=xs=>xs.reduce(add,q(0));
const fac=k=>{let a=1n;for(let i=2;i<=k;i++)a*=BigInt(i);return a;};
const df=k=>{let a=1n;for(let i=k;i>=1;i-=2)a*=BigInt(i);return a;};
function sqrtceil(a){let b=1n,c=a+1n;while(b<c){const m=(b+c)/2n;if(m*m>=a)c=m;else b=m+1n;}return b;}
const b=k=>sqrtceil(fac(k)>2n**BigInt(k)?fac(k):2n**BigInt(k));
for(let k=0;k<=20;k++){
 ok(b(k)**2n>=fac(k));ok(b(k)**2n>=2n**BigInt(k));
 for(let s=1;s<=31;s++){
  const U=q(s,17),u2=pow(U,2),L=add(q(1),u2),x=div(u2,L);
  for(let d=Math.ceil(k/2);d<=10;d++){
   // Squared monomial and the stereographic denominator inequality.
   for(const h of [0,1,5,13,100]){
    const v2=mul(q(1+h),u2),y=mul(q(1+h),x);
    const actual=div(pow(v2,k),pow(L,2*d));
    ok(le(actual,pow(y,k)));
    if(h<=1)ok(le(pow(y,k),q(b(k)**2n)));
    else {
     const e0=div(pow(y,k),q(fac(k)));
     // Single Taylor coefficient establishes the exponential estimate.
     ok(le(pow(y,k),mul(q(b(k)**2n),e0)));
    }
   }
  }
 }
}
function sphere(a){if(a.some(v=>v%2))return q(0);const k=a.reduce((x,y)=>x+y,0)/2;return q(a.map(v=>df(v-1)).reduce((x,y)=>x*y,1n),2n**BigInt(k)*fac(k+1));}
for(let i=0;i<=9;i++)for(let j=0;j<=8;j++)for(let k=0;k<=8;k++)for(let l=0;l<=8;l++){
 const a=[i,j,k,l];
 eq(sphere(a),sum(a.map((_,t)=>sphere(a.map((x,m)=>x+(t===m?2:0))))));
}
function atomMass(w,z){return w.map((p,j)=>q(p,z[j]));}
for(let k=0;k<108;k++){
 const w=Array.from({length:9},(_,j)=>1n+BigInt((k+7*j)%41));
 const p=Array.from({length:9},(_,j)=>BigInt(((k*7+j*19)%35)-17));
 const c=1n+BigInt(k%11), A=p.map(z=>c*(z<0n?-z:z));
 const B=A.reduce((x,y)=>x>y?x:y,1n);
 const proposalTotal=w.reduce((x,y)=>x+y,0n);
 const target=Array.from({length:9},(_,j)=>w[j]*w[j]*A[j]), Z=target.reduce((x,y)=>x+y,0n);
 // Positionwise cancellation of the half-weight; use B' >= w A.
 const BB=B*w.reduce((x,y)=>x>y?x:y,1n);
 const eta=q(Z,proposalTotal*BB);
 for(let j=0;j<w.length;j++)eq(mul(q(w[j],proposalTotal),q(w[j]*A[j],BB)),mul(eta,q(target[j],Z)));
 const moment=m=>{let a=0n;for(let j=0;j<w.length;j++)a+=w[j]*w[j]*(p[j]<0n?-p[j]:p[j])**BigInt(m);
 return a;};
 ok(moment(2)**3n<=moment(1)**2n*moment(4));
 // Original signed means after positive absolute-reference reweighting.
 const raw=p.reduce((r,z,j)=>r+z*w[j]*w[j],0n);
 const from=sum(p.map((z,j)=>A[j]===0n?q(0):mul(q(target[j],Z),q(z,A[j]))));
 eq(from,q(raw,Z));eq(mul(from,from),q(raw*raw,Z*Z));
}

const pol=[[q(1)],[q(0),q(2)]];
for(let k=1;k<20;k++){
 pol.push(Array.from({length:k+2},(_,i)=>div(sub(mul(q(2*(2*k+1)),pol[k][i-1]??q(0)),mul(q(k),pol[k-1][i]??q(0))),q(k+1))));
}
function contract(a,b){return sum(a.flatMap(([_,_d],i)=>b.map((__,j)=>(i+j)%2?q(0):mul(mul(a[i],b[j]),q(1,BigInt(i+j+1)*2n**BigInt(i+j))))));}
for(let i=0;i<pol.length;i++)for(let j=0;j<pol.length;j++)eq(contract(pol[i],pol[j]),i===j?q(1,2*i+1):q(0));
function abs([a,b]){return [a<0n?-a:a,b];}
function plan(d){
 let K=q(0);
 for(let i=0;i<=2*d;i++)for(let j=0;j<=2*d-i;j++)for(let k=0;k<=2*d-i-j;k++){
  let cell=q(0);
  for(let a=0;a<=i;a++)for(let t=0;t<=j;t++)for(let c=0;c<=k;c++){
   let v=abs(mul(mul(pol[i][a],pol[j][t]),pol[k][c]));
   if(v[0])cell=add(cell,mul(v,q(b(a+t+c))));
  }
  K=add(K,mul(q((2*i+1)*(2*j+1)*(2*k+1)),cell));
 }
 return K;
}
const K8=plan(8),K10=plan(10);
ok(le(K8,K10));
const floor=div(pow(q(4,7),13),mul(q(100),K10));
ok(le(q(1,10n**50n),floor)); // floor is intentionally conservative.
console.log(JSON.stringify({exactChecks:n,K8:K8.map(String),K10:K10.map(String),floor:floor.map(String)}));