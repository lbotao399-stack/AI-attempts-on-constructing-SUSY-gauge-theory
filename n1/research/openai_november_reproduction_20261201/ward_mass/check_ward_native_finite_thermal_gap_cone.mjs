import assert from 'node:assert/strict';
let checks=0;const ok=x=>{assert(x);checks++;};const eq=(x,y)=>{assert.deepStrictEqual(x,y);checks++;};
const g=(a,b)=>b?g(b,a%b):a<0n?-a:a;
const q=(a,b=1)=>{a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b;}const c=g(a,b);return [a/c,b/c];};
const add=([a,b],[c,d])=>q(a*d+b*c,b*d),sub=([a,b],[c,d])=>q(a*d-b*c,b*d),mul=([a,b],[c,d])=>q(a*c,b*d),div=([a,b],[c,d])=>q(a*d,b*c);
const pow=([a,b],n)=>q(a**BigInt(n),b**BigInt(n)),zero=q(0),one=q(1),sum=x=>x.reduce(add,zero);
const rng=n=>Array.from({length:n},(_,i)=>i),dot=(a,b)=>sum(a.map((x,i)=>mul(x,b[i])));
const n=11,U=[[one],[q(2),q(2)]];
while(U.length<n){
  const k=U.length,a=U[k-1],b=U[k-2];
  U.push(rng(k+1).map(i=>sub(mul(q(2),add(a[i]??zero,a[i-1]??zero)),b[i]??zero)));
}
const recover=w=>{let s=[];for(let k=0;k<w.length;k++)s.push(div(sub(w[k],dot(U[k].slice(0,k),s)),U[k][k]));return s;};
const E=(b,x)=>dot(b,b.map((_,k)=>pow(x,k)));
const quad=(s,p,j)=>sum(p.flatMap((a,i)=>p.map((b,k)=>mul(s[i+k+j],mul(a,b)))));
for(let m=1;m<=9;m++)for(let den=1;den<=8;den++){
 const t=rng(5).map(k=>q(m*k+k+1,den+k)),w=rng(5).map(k=>q(k*k+1,den+m));
 const s=rng(n).map(j=>dot(w,t.map(v=>pow(v,j))));
 const clocks=U.map(p=>dot(w,t.map(x=>E(p,x))));
 eq(recover(clocks),s);
 const u=t[0],z=add(u,one);
 let prev=one, now=mul(q(2),z);
 eq(E(U[0],u),prev);eq(E(U[1],u),now);
 for(let k=2;k<n;k++){const newest=sub(mul(mul(q(2),z),now),prev);eq(E(U[k],u),newest);prev=now;now=newest;}
 for(let seed=-3;seed<=4;seed++)for(let shift=0;shift<=1;shift++){
  const p=rng(6-shift).map(k=>q((k+1)*(k+seed)-m,den+1));
  const v=quad(s,p,shift);
  eq(v,dot(w,t.map(x=>mul(pow(x,shift),pow(E(p,x),2)))));
  ok(v[0]>=0n);
 }
}
const silly=[one,zero,one];
eq(quad(silly,[q(3),q(-7)],0),q(58));
eq(quad(silly,[q(3)],1),zero);
console.log(checks+" exact thermal-gap cone checks");
