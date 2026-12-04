import assert from 'node:assert/strict';
const I=[[1n,0n],[0n,1n]];
const mul=(a,b)=>a.map(r=>[0,1].map(j=>r[0]*b[0][j]+r[1]*b[1][j]));
const tr=a=>[[a[0][0],a[1][0]],[a[0][1],a[1][1]]];
const inv=a=>[[a[1][1],-a[0][1]],[-a[1][0],a[0][0]]];
const eff=(p,q)=>[[1n+p*q,p],[q,1n]];
const abs=x=>x<0n?-x:x;
const det=a=>a[0][0]*a[1][1]-a[0][1]*a[1][0];
const n=a=>a.flat().reduce((s,x)=>s+x*x,0n);
const product=l=>l.reduce(mul,I);
let count=0;
const eq=(x,y)=>{assert.deepEqual(x,y);count++;};
const ok=x=>{assert.ok(x);count++;};
for(let i=-3;i<=3;i++)for(let j=-3;j<=3;j++)for(let k=-3;k<=3;k++){
 let [a,b,c]=[BigInt(i),BigInt(j),BigInt(k)];
 const F=[eff(a,0n),eff(0n,b),eff(c,1n)];
 const G=[eff(a,2n),eff(1n,b),eff(c-1n,1n)];
 let L=I;
 for(let t=F.length-1;t>=0;t--){
    const H=product(G.slice(0,t));
    L=mul(L,mul(mul(mul(H,G[t]),inv(F[t])),inv(H)));
 }
 eq(L,mul(product(G),inv(product(F))));
 const A=eff(a,b),B=eff(c,a-1n);
 const X=[[a,b-1n],[c,a+1n]],Y=[[c,b+1n],[a,2n]];
 const xx=mul(mul(A,X),B),yy=mul(mul(A,Y),B);
 const capp=n(A)*n(B);
 ok(n(xx)*n(Y)*capp*capp>=n(yy)*n(X));
 eq(mul(tr(A),tr(B)),tr(mul(B,A)));
 const links=[a,b,c].map(abs).reduce((q,x)=>q+x,0n);
 let perturb=a*6n, perturbInv=-4n*perturb;
 ok(abs(perturb)<=6n*links&&abs(perturbInv)<=24n*links);
}
eq(2*4*8*6+16*(6+24),864);
eq(128*864,110592);
eq(128*128,16384);
eq(2*110592,221184);
console.log(count+' exact checks');
