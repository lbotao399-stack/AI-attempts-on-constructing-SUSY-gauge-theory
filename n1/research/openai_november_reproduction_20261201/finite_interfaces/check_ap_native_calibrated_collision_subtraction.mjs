import assert from 'node:assert/strict';
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
const q=(a,b=1)=>{a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b;}let z=gcd(a,b);return [a/z,b/z]};
const add=([a,b],[c,d])=>q(a*d+b*c,b*d),mul=([a,b],[c,d])=>q(a*c,b*d),sub=(x,[c,d])=>add(x,[-c,d]),div=([a,b],[c,d])=>q(a*d,b*c),pow=([a,b],k)=>q(a**BigInt(k),b**BigInt(k));
const le=([a,b],[c,d])=>a*d<=b*c; let tests=0;
const eq=(x,y)=>{assert.deepStrictEqual(x,y);tests++};const ok=x=>{assert(x);tests++};
for(let d=2;d<=18;d++)for(let i=1;i<d;i++)for(let m=2;m<=7;m++){
 const Q=q(i,d), a=q(1,m), t=sub(q(1),Q), b2=div(pow(t,2),mul(pow(a,2),Q));
 const c0=div(t,a), c1=q(1), c2=div(mul(a,add(q(1),Q)),t);
 eq(mul(mul(b2,a),div(Q,t)),c0);
 eq(mul(mul(b2,pow(a,2)),div(Q,pow(t,2))),c1);
 eq(mul(mul(b2,pow(a,3)),div(mul(Q,add(q(1),Q)),pow(t,3))),c2);
 for(let J=1;J<=8;J++){
   const K=J+1, x=mul(q(K),a), z=pow(Q,J);
   const moments=[q(0),q(0),q(0)];
   for(let r=1;r<=J;r++)for(let k=0;k<3;k++)
     moments[k]=add(moments[k],mul(mul(b2,a),mul(pow(mul(q(r),a),k),pow(Q,r))));
   eq(add(moments[0],mul(z,c0)),c0);
   eq(add(moments[1],mul(z,add(mul(mul(q(J),a),c0),c1))),c1);
   eq(add(moments[2],mul(z,add(add(mul(pow(mul(q(J),a),2),c0),mul(mul(q(2*J),a),c1)),c2))),c2);
   const ground=add(add(mul(q(2),moments[0]),mul(q(-3),moments[1])),mul(q(5),moments[2]));
   const ct=add(mul(q(2),moments[0]),mul(q(-3),moments[1])), gap=sub(ground,ct);
   eq(gap,mul(q(5),moments[2]));
   ok(le(gap,mul(q(5),c2)));
   const excited=mul(b2,mul(a,div(add(add(q(2),mul(q(-3),x)),mul(q(5),pow(x,2))),pow(Q,K))));
   const w=pow(Q,8*K), exc=sub(excited,ct);
   const norm=div(add(pow(gap,2),mul(w,pow(exc,2))),add(q(1),w));
   const vacuumOverlap=div(add(gap,mul(w,exc)),add(q(1),w));
   ok(le(pow(vacuumOverlap,2),norm));
 }
}
console.log(tests+' exact collision-counterterm and AP norm checks');
