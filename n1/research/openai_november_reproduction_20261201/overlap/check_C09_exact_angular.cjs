const abs=x=>x<0n?-x:x,gcd=(x,y)=>y?gcd(y,x%y):abs(x);
const F=(n,d=1n)=>{if(d<0n)return F(-n,-d);const g=gcd(n,d);return [n/g,d/g]};
const add=(a,b)=>F(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),mul=(a,b)=>F(a[0]*b[0],a[1]*b[1]);
const q=n=>F(BigInt(n)),eq=(a,b)=>a[0]===b[0]&&a[1]===b[1];
const dblfac=x=>{let v=1n;for(let j=x;j>1n;j-=2n)v*=j;return v};
const moment=(a,b)=>{let denom=1n;for(let j=0n;j<a+b;j++)denom*=4n+2n*j;return F(dblfac(2n*a-1n)*dblfac(2n*b-1n),denom)};
let count=0;
for(let d=0;d<4;d++)for(let eps=0;eps<4;eps++) if(d!==eps){
 // Angular bracket = 1 - 2 u_eps² - 2 u_d² + 8 u_eps² u_d².
 const B=add(add(add(q(1),mul(q(-2),moment(1n,0n))),mul(q(-2),moment(0n,1n))),mul(q(8),moment(1n,1n)));
 if(!eq(B,F(1n,3n)))throw Error("transverse spherical log");
 if(!eq(mul(mul(q(4),B),F(2n,2n)),F(4n,3n)))throw Error("one adjoint Majorana");
 count+=2;
}
let poles=0;
for(let mask=0;mask<16;mask++){
 const t=Array.from({length:4},(_,j)=>2n*BigInt((mask>>j)&1)),x=t.reduce((s,b)=>s+b,-1n);
 const norm2=x*x;
 let check=1n;for(let j=0;j<4;j++)for(let l=j+1;l<4;l++)check+=2n*t[j]*t[l];
 if(check!==norm2 || norm2<1n)throw Error('kernel corner');
 const D=F(1n+x/abs(x),2n);
 if(D[0]===0n)poles++;
 if(mask>0 && !eq(D,q(1))) throw Error('massive doubler');
 count+=2;
}
if(poles!==1)throw Error('pole count');
count++;
const V=add(F(4n,12n),q(-2)),G=F(1n,12n),D=add(F(4n,12n),q(-1));
const g=mul(q(8),add(mul(F(1n,2n),V),mul(q(-1),G)));
const f=mul(q(8),mul(F(-1n,4n),D));
if(!eq(g,F(-22n,3n))||!eq(f,F(4n,3n))||!eq(add(g,f),q(-6)))throw Error('proper time signs');
count+=3;
// Wilson inverse coupling: 4(1-tr exp(i x sigma/2)/2) polynomial x².
if(!eq(mul(q(4),F(1n,8n)),F(1n,2n)))throw Error('Maxwell normalization');
if(!eq(mul(q(3),F(1n,3n)),q(1)))throw Error('actual blocked mass insertion coefficient');
count+=2;

console.log(count);

