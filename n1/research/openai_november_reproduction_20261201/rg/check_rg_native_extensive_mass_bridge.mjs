// Exact tests of extensive mass bridge overlap, ratios, and combined grid.
import assert from 'node:assert/strict';
let tests=0;
const chk=x=>{assert(x);tests++};
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
const q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(b<0){a=-a;b=-b}const g=gcd(a,b);return [a/g,b/g]};
const add=([a,b],[c,d])=>q(a*d+b*c,b*d),mul=([a,b],[c,d])=>q(a*c,b*d);
const div=([a,b],[c,d])=>q(a*d,b*c),sub=([a,b],[c,d])=>add([a,b],[-c,d]);
const abs=([a,b])=>[a<0?-a:a,b], le=(x,y)=>sub(x,y)[0]<=0n;
const sum=a=>a.reduce(add,q(0)), eq=(a,b)=>le(a,b)&&le(b,a);
for(let a=1;a<=9;a++)for(let b=1;b<=9;b++)for(let c=1;c<=8;c++)for(let d=1;d<=8;d++){
  const p=[q(a),q(b),q(a+b)], u=[q(c),q(d),q(c+2*d)];
  const P=sum(p), U=sum(u), g=div(U,P);
  const pn=p.map(x=>div(x,P)), un=u.map(x=>div(x,U));
  const tv=mul(q(1,2),sum(pn.map((x,i)=>abs(sub(x,un[i])))));
  for(const l of [q(1,2),q(1),q(2)]){
    const lam=mul(g,l);
    let n=q(0),v=q(0);
    for(let i=0;i<p.length;i++){
      const z=add(u[i],mul(lam,p[i]));
      n=add(n,mul(pn[i],div(u[i],z)));v=add(v,mul(un[i],div(mul(lam,p[i]),z)));
    }
    chk(eq(mul(lam,div(n,v)),g));
    chk(le(mul(q(1,4),sub(q(1),tv)),n));
    chk(le(mul(q(1,4),sub(q(1),tv)),v));
  }
}
for(let k=1;k<=20;k++)for(let B=1;B<=20;B++){
  // A(s)=B s on first half, B/2 afterwards: exact flat levels allowed.
  const grid=[];
  for(let j=0;j<=k;j++)grid.push(q(j,k),q(j,2*k));
  grid.sort((a,b)=>Number(sub(a,b)[0])).push(q(1));
  const x=grid.filter((a,i)=>i===0||!eq(a,grid[i-1]));
  const A=t=>le(t,q(1,2))?mul(q(B),t):q(B,2);
  chk(x.length<=2*k+1);
  for(let i=1;i<x.length;i++){
    const h=sub(x[i],x[i-1]), shift=sub(A(x[i]),A(x[i-1]));
    chk(le(h,q(1,k)));
    chk(le(shift,q(B,2*k)));
    chk(le(mul(h,shift),q(B,2*k*k)));
  }
}
for(let k=1;k<=15;k++)for(let n=1;n<=12;n++){
  const wt=Array.from({length:k+1},(_,i)=>Array.from({length:4},(_,j)=>q(BigInt(j+1)*BigInt(n+j)**BigInt(i))));
  const Z=wt.map(sum);
  let second=q(1);
  for(let i=1;i<=k;i++){
    const zz=sum(wt[i].map((x,j)=>div(mul(x,x),wt[i-1][j])));
    second=mul(second,div(mul(zz,Z[i-1]),mul(Z[i],Z[i])));
  }
  let next=q(0);
  for(let j=0;j<4;j++)next=add(next,mul(wt[k][j],q(n+j)));
  chk(eq(second,div(mul(next,Z[0]),mul(Z[k],Z[1]))));
}
console.log(tests+" exact reciprocal overlap, combined-grid, and telescoping comparisons");