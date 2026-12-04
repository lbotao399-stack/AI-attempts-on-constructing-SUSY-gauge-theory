import assert from "node:assert/strict";
let checks=0;
function mul(a,b){const c=Array(a.length+b.length-1).fill(0n);a.forEach((x,i)=>b.forEach((y,j)=>c[i+j]+=x*y));return c;}
function ev(p,x){return p.reduceRight((a,c)=>a*x+c,0n);}
const C=[[2n],[0n,1n]];
for(let l=2;l<=40;l++){
 let d=mul([0n,1n],C[l-1]);C[l-2].forEach((x,i)=>d[i]-=x);C.push(d);
}
for(let l=1;l<=40;l++){
 const p=C[l], j=BigInt(l);
 assert.equal(ev(p,2n),2n);
 const d=p.slice(1).map((x,i)=>x*BigInt(i+1));
 const dd=d.slice(1).map((x,i)=>x*BigInt(i+1));
 assert.equal(ev(d,2n),j*j);
 assert.equal(6n*ev(dd,2n),j*j*(j*j-1n));
 // If x=z+1/z, evaluate scaled Laurent through exact integer recurrence.
 for(let den=1n;den<=8n;den++)for(let z=1n;z<=10n;z++){
  const n=z*z+den*den,b=z*den;
  const sc=p.reduce((v,c,i)=>v+c*n**BigInt(i)*b**BigInt(l-i),0n);
  assert.equal(sc,z**BigInt(2*l)+den**BigInt(2*l));checks++;
 }
 checks+=3;
}
for(let r=1n;r<=6n;r++)for(let T=2n;T<=140n;T++)for(let J=1n;J<=130n;J++){
 // E=e^(r+1), e=1/J. Take max(1,floor sqrt(T/J)).
 const q=T/J;let L=1n;while((L+1n)**2n<=q)L++;
 if(L>1n) assert.ok(J*L*L<=T);
 assert.ok(T**r<=4n**r*(L*L*J)**r);
 checks+=L>1n?2:1;
}
console.log(checks+" exact checks");