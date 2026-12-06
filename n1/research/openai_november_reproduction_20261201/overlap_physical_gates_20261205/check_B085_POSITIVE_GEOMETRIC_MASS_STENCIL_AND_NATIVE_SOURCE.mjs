// Exact rational control for the geometric positive mass filter.
const abs=x=>x<0n?-x:x;
function gcd(a,b){a=abs(a);b=abs(b);while(b){const t=a%b;a=b;b=t;}return a||1n;}
function q(a,b=1n){a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b;}if(!b)throw Error("division by zero");const d=gcd(a,b);return [a/d,b/d];}
const mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]),sub=(a,b)=>q(a[0]*b[1]-a[1]*b[0],a[1]*b[1]), div=(a,b)=>q(a[0]*b[1],a[1]*b[0]);
const add=(a,b)=>sub(a,[-b[0],b[1]]);
const le=(a,b)=>a[0]*b[1]<=a[1]*b[0], eq=(a,b)=>le(a,b)&&le(b,a);
const z=q(0),o=q(1),h=q(1,2),power=j=>j<0?q(1,2n**BigInt(-j)):q(2n**BigInt(j));
const Q=(r,u)=>div(u,add(r,u)),F=(r,u)=>mul(sub(o,r),Q(r,u));
const G=(r,u,c)=>c.reduce((s,f)=>mul(s,Q(r,mul(f,u))),sub(o,r));
let n=0;const ok=x=>{if(!x)throw Error("assert "+n);n++;};
for(let k=1;k<=9;k++){
 const c=Array.from({length:k},(_,i)=>power(i));
 const a=c.map((x,i)=>c.reduce((w,y,j)=>i===j?w:mul(w,div(y,sub(y,x))),o));
 const coeff=Array.from({length:k+1},(_,i)=>sub(a[i-1]??z,a[i]??z));
 const total=coeff.reduce((s,t)=>add(s,q(abs(t[0]),t[1])),z);
 ok(le(total,q(51)));
 if(k===3)ok(coeff.every((x,i)=>eq(x,q([-8,14,-7,1][i],3))));
 for(let x=0;x<=18;x++)for(let b=1;b<=12;b++){
  const r=q(x,18),u=q(b,4*(b*b+3)),d=sub(G(r,u,c),G(r,mul(h,u),c));
  ok(le(z,d));if(x===0||x===18)ok(eq(d,z));
  const aShort=c.slice(0,k-1).reduce((s,w)=>mul(s,Q(r,mul(w,u))),o);
  const dFact=mul(mul(sub(o,r),aShort),sub(Q(r,mul(c[k-1],u)),Q(r,mul(h,u))));
  ok(eq(d,dFact));
  const sum=coeff.reduce((s,w,i)=>add(s,mul(w,F(r,mul(power(i-1),u)))),z);
  ok(eq(d,sum));
  let b0=u, tel=z;
  for(let j=0;j<4;j++){let b1=mul(h,b0);tel=add(tel,sub(G(r,b0,c),G(r,b1,c)));b0=b1;}
  ok(eq(add(tel,G(r,b0,c)),G(r,u,c)));
 }
}
console.log(n+" exact positive filter, mass stencil and finite remainder assertions");
