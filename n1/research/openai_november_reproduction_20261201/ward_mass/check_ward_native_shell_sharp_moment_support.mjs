import assert from "node:assert/strict";
const gcd=(a,b)=>b?gcd(b,a%b):(a<0n?-a:a);
const Q=(n,d=1n)=>{n=BigInt(n);d=BigInt(d);if(!d)throw Error("zero denominator");if(d<0n){n=-n;d=-d;}const s=gcd(n,d);return [n/s,d/s];};
const add=([a,b],[c,d])=>Q(a*d+c*b,b*d), neg=([a,b])=>[-a,b], sub=(a,b)=>add(a,neg(b));
const mul=([a,b],[c,d])=>Q(a*c,b*d), div=([a,b],[c,d])=>Q(a*d,b*c), sq=x=>mul(x,x);
const le=([a,b],[c,d])=>a*d<=b*c, eq=(a,b)=>assert.deepEqual(a,b);
const zero=Q(0), one=Q(1);
let checks=0, feasible=0, active=[0,0,0];
for(let d=3;d<=12;d++)for(let i=1;i<d;i++)for(let j=1;j<d;j++)for(let k=0;k<=2*d;k++){
 const q=Q(i,d), bq=sub(one,q), mu=Q(j,d), alpha=Q(k,d);
 const v=mul(mul(q,bq),sq(alpha)), vmax=mul(mu,sub(one,mu));
 if(!le(v,vmax))continue;
 feasible++;
 const ds=[div(mu,bq),div(sub(one,mu),q),alpha];
 let k0=0;for(let h=1;h<3;h++)if(le(ds[h],ds[k0]))k0=h;
 active[k0]++;
 const contrast=ds[k0], x=sub(mu,mul(bq,contrast)), y=add(mu,mul(q,contrast));
 assert.ok(le(zero,x)&&le(x,y)&&le(y,one));checks++;
 const vb=mul(mul(q,bq),sq(contrast));
 assert.ok(le(vb,v)&&le(v,vmax));checks++;
 const rest=sub(vmax,vb), rho=rest[0]===0n?zero:div(sub(v,vb),rest);
 assert.ok(le(zero,rho)&&le(rho,one));checks++;
 // (value, joint law weight, A tag); [0,1] support here, then affine transport.
 const law=[[x,mul(q,sub(one,rho)),1],[zero,mul(mul(q,rho),sub(one,x)),1],[one,mul(mul(q,rho),x),1],
            [y,mul(bq,sub(one,rho)),0],[zero,mul(mul(bq,rho),sub(one,y)),0],[one,mul(mul(bq,rho),y),0]];
 const E=f=>law.reduce((acc,[z,w,a])=>add(acc,mul(w,f(z,a))),zero);
 eq(E(()=>one),one);eq(E((z,a)=>Q(a)),q);eq(E(z=>z),mu);eq(sub(E(sq),sq(mu)),v);eq(E((z,a)=>mul(z,Q(a))),mul(q,x));checks+=5;
 const l=Q(-2,3), u=Q(7,4), span=sub(u,l), mu2=add(l,mul(span,mu)), x2=add(l,mul(span,x));
 const h=z=>add(l,mul(span,z)), v2=mul(v,sq(span));
 eq(E(z=>h(z)),mu2);eq(sub(E(z=>sq(h(z))),sq(mu2)),v2);eq(E((z,a)=>mul(h(z),Q(a))),mul(q,x2));checks+=3;
 const terms=[mul(q,l),sub(mu2,mul(bq,u)),sub(mul(q,mu2),mul(mul(mul(q,bq),alpha),span))];
 eq(mul(q,x2),terms[k0]);assert.ok(terms.every(t=>le(t,terms[k0])));checks+=2;
}
assert.ok(active.every(x=>x>0));checks++;
console.log({checks,feasible,active});
