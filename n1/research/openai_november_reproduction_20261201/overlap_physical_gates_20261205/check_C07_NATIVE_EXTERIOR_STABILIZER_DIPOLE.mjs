// Exact fundamental quaternion covariance, conjugation stabilizer and axis tests.
const q=(a,b,c,d)=>[BigInt(a),BigInt(b),BigInt(c),BigInt(d)], I=q(1,0,0,0), X=q(0,1,0,0), Y=q(0,0,1,0), Z=q(0,0,0,1);
const mul=(a,b)=>[a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3],a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2],a[0]*b[2]-a[1]*b[3]+a[2]*b[0]+a[3]*b[1],a[0]*b[3]+a[1]*b[2]-a[2]*b[1]+a[3]*b[0]];
const bar=a=>[a[0],-a[1],-a[2],-a[3]], dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0n), eq=(a,b)=>a.every((x,i)=>x===b[i]), neg=a=>a.map(x=>-x), add=(a,b)=>a.map((v,i)=>v+b[i]), conj=(g,v)=>mul(mul(g,v),bar(g));
const gs=[I,X,Y,Z,q(1,1,1,1),q(1,1,1,-1),q(1,2,3,4),q(0,1,-2,3)];
const qs=Array.from({length:512},(_,i)=>q((i%11)-5,(i*17%29)-14,(i*13%31)-15,(i*7%53)-26));
let checks=0; const ck=b=>{if(!b)throw Error(checks);checks++};
for(const g of gs)for(const u of qs){const v=qs[(checks*97+3)%qs.length], ng=dot(g,g), z=conj(g,u), w=conj(g,v);
 ck(dot(z,w)===ng*ng*dot(u,v));ck(eq(mul(z,w),conj(g,mul(u,v)).map(x=>x*ng)));
 ck(eq(conj(g,bar(u)),bar(z)));ck(eq(conj(g,add(u,v)),add(z,w)));
 ck(eq(conj(g,u.map((x,i)=>i? -x:x)),z.map((x,i)=>i?-x:x)));
}
for(const d of qs){const imag=d.map((x,i)=>i?x:0n), hx=conj(X,imag),hy=conj(Y,imag),hz=conj(Z,imag);
 ck(eq(add(add(imag,hx),add(hy,hz)),q(0,0,0,0)));
 ck(eq(add(imag,hz),[0n,0n,0n,2n*d[3]]));
 ck(eq(conj(X,Z),neg(Z)));
}
console.log(checks+" exact quaternion and stabilizer checks");