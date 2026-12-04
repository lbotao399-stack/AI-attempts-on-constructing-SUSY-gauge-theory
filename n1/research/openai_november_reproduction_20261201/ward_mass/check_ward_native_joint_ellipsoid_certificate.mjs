import assert from 'node:assert/strict';
const gcd=(a,b)=>b?gcd(b,a%b):(a<0n?-a:a);
function q(a,b=1n){a=BigInt(a);b=BigInt(b);if(!b)throw Error("zero");if(b<0n){a=-a;b=-b}const g=gcd(a,b);return[a/g,b/g];}
const add=([a,b],[c,d])=>q(a*d+c*b,b*d);
const mul=([a,b],[c,d])=>q(a*c,b*d);
const div=([a,b],[c,d])=>q(a*d,b*c);
const sub=(x,[a,b])=>add(x,[-a,b]);
function psd(M){const n=M.length;if(!n)return true;const p=M[0][0];
 if(p[0]<0n)return false;
 if(!p[0])return M[0].every(e=>!e[0])&&psd(M.slice(1).map(r=>r.slice(1)));
 return psd(M.slice(1).map((r,i)=>r.slice(1).map((v,j)=>sub(v,div(mul(r[0],M[0][j+1]),p)))));
}
const cert=(la,ga)=>[[add(q(1,400),la),q(0),q(1,200)],[q(0),la,q(0)],[q(1,200),q(0),sub(sub(q(1,100),ga),la)]];
assert.ok(psd(cert(q(1,400),q(1,400))));
assert.ok(!psd(cert(q(1,400),q(1,399))));
assert.ok(psd(cert(q(11,4000),q(1,500))));
let checks=3;
for(let u=-40;u<=40;u++)for(let v=-40;v<=40;v++){
 if(u*u+v*v>1600)continue;
 const x=q(u,80),y=q(v,160),t=add(q(1),x),w=add(t,y),s=sub(w,div(t,q(100)));
 const f=sub(mul(t,w),mul(t,s));
 assert.deepEqual(f,div(mul(t,t),q(100)));
 const G=q(1,400),la=q(1,400);
 const M=cert(la,G),p=[q(u,40),q(v,40),q(1)];
 let g=q(0);
 for(let j=0;j<3;j++)for(let k=0;k<3;k++)g=add(g,mul(p[j],mul(M[j][k],p[k])));
 const r=sub(q(1),add(mul(p[0],p[0]),mul(p[1],p[1])));
 assert.ok(g[0]>=0n);
 assert.deepEqual(sub(f,G),add(g,mul(la,r)));checks+=3;
}
console.log(checks+" exact Ward ellipsoid assertions");
