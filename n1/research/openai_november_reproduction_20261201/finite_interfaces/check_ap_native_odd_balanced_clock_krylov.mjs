// Run with Node; every pair is one even/odd block. Common AP normalization suppressed.
let z=0; function check(a){if(!a)throw Error("failure");++z;}
for(let r=1n;r<=32n;r++){
const f=[[2n,1n,10n,[2n**50n,r,1n,0n]],[2n,1n,10n,[0n,2n**50n,0n,1n]],[1n,1n,8n,[3n,5n,r,7n]],[4n,1n,17n,[1n,1n,2n,0n]],[4n,1n,17n,[1n,0n,0n,3n]],[0n,1n,0n,[9n,6n,13n,8n]]];
const w=(t,s,k)=>t**BigInt(36-k)*s**BigInt(k)+s**BigInt(36-k)*t**BigInt(k);
const C=(k,i,j)=>f.reduce((a,[t,s,x,b])=>a+w(t,s,k)*b[i]*b[j],0n);
const mu=(d,i,j)=>f.reduce((a,[t,s,x,b])=>a+w(t,s,12)*x**BigInt(d)*b[i]*b[j],0n);
for(let d=0;d<=10;d++)for(let i=0;i<4;i++)for(let j=i;j<4;j++){
 let s=0n,b=1n;for(let k=0;k<=d;k++){let l=Math.abs(d-2*k);s+=b*(C(12-l,i,j)+C(12+l,i,j));b=b*BigInt(d-k)/BigInt(k+1);}
 check(s*8n**BigInt(d)===2n**BigInt(d+1)*mu(d,i,j));
}
const p=x=>(x-8n)*(17n-x); const E=x=>(x-10n)**2n;
const g=(h,i,j)=>f.reduce((a,[t,s,x,b])=>a+w(t,s,12)*h(x)*b[i]*b[j],0n);
const G=g(x=>p(x)**2n,2,2);
check(G>0n&&g(x=>p(x)**2n,3,3)===G&&g(x=>p(x)**2n,2,3)===0n);
for(let i=2;i<4;i++)for(let j=i;j<4;j++)check(g(x=>p(x)**2n*E(x),i,j)===0n);
const PSD=(a,b,c)=>check(a>=0n&&c>=0n&&a*c>=b*b);
const e=(i,j)=>g(x=>E(x)-1n,i,j);
PSD(e(2,2),e(2,3),e(3,3));
const h=(i,j)=>g(p,i+2,j);
const hh=(i,j)=>h(0,i)*h(0,j)+h(1,i)*h(1,j);
const m=(i,j)=>2n*hh(i,j)-G*C(12,i,j);
PSD(m(0,0),m(0,1),m(1,1));
for(let i=0;i<2;i++)for(let j=i;j<2;j++)check(hh(i,j)===G*g(x=>BigInt(x===10n),i,j));
}
console.log(z + ' exact assertions passed');
