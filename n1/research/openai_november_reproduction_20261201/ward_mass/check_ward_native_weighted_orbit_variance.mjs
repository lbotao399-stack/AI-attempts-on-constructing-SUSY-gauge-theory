import assert from 'node:assert/strict';
const gcd=(a,b)=>b?gcd(b,a%b):(a<0n?-a:a);
function q(a,b=1){a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b}const d=gcd(a,b);return [a/d,b/d];}
const A=([a,b],[c,d])=>q(a*d+c*b,b*d), M=([a,b],[c,d])=>q(a*c,b*d), D=([a,b],[c,d])=>q(a*d,b*c), N=([a,b])=>[-a,b], S=(a,b)=>A(a,N(b)), sq=a=>M(a,a);
let checks=0;
for(let a=1;a<12;a++)for(let b=1;b<12;b++)for(let u=-4;u<5;u++)for(let v=-4;v<5;v++){
 const p=q(a,a+b), t=q(b,a+b), x=q(u),y=q(v);
 const E=A(M(p,x),M(t,y)), V=S(A(M(p,sq(x)),M(t,sq(y))),sq(E));
 assert.deepEqual(V,M(M(p,t),sq(S(x,y))));checks++;
 const G=D(A(x,y),q(2)), O=D(S(x,y),q(2));
 const h=S(p,t);
 assert.deepEqual(E,A(G,M(h,O)));
 assert.deepEqual(V,M(S(q(1),sq(h)),sq(O)));checks+=2;
}
for(let a=1;a<10;a++)for(let b=1;b<10;b++)for(let j=1;j<16;j++){
 const ca=q(a*a),cb=q(b*b),opt=q((a+b)**2),p=q(j,16),t=S(q(1),p);
 assert.ok(S(A(D(ca,p),D(cb,t)),opt)[0]>=0n);
 const po=q(a,a+b);assert.deepEqual(A(D(ca,po),D(cb,S(q(1),po))),opt);
 const e=q(1,7),def=A(M(S(q(1),e),po),M(e,q(1,2)));
 assert.ok(S(D(opt,S(q(1),e)),A(D(ca,def),D(cb,S(q(1),def))))[0]>=0n);checks+=3;
}
for(let j=2;j<=20;j++){
 const e=q(1,j), secondP=D(e,q(2));
 assert.deepEqual(S(D(q(1,4),secondP),q(1,4)),S(D(q(1,2),e),q(1,4)));checks++;
}
console.log(checks+" exact weighted-orbit and defensive allocation checks");
