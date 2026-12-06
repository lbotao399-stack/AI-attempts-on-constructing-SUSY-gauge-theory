// Exact replay: integer quaternion Cayley identity and genuine staple regrouping.
const q=(a,b,c,d)=>[BigInt(a),BigInt(b),BigInt(c),BigInt(d)];
const A=(x,y)=>x.map((z,i)=>z+y[i]), S=(x,t)=>x.map(z=>z*t), C=x=>x.map((z,i)=>i?-z:z);
const M=(x,y)=>[
 x[0]*y[0]-x[1]*y[1]-x[2]*y[2]-x[3]*y[3],
 x[0]*y[1]+x[1]*y[0]+x[2]*y[3]-x[3]*y[2],
 x[0]*y[2]-x[1]*y[3]+x[2]*y[0]+x[3]*y[1],
 x[0]*y[3]+x[1]*y[2]-x[2]*y[1]+x[3]*y[0]];
const dot=(x,y)=>x.reduce((s,z,i)=>s+z*y[i],0n), L=x=>dot(x,x);
const im=x=>[0n,...x.slice(1)], cr=(x,y)=>S(A(M(im(x),im(y)),S(M(im(y),im(x)),-1n)),1n).map(z=>z/2n);
let chk=0;const t=x=>{if(!x)throw Error("check "+chk);chk++};
const eq=(x,y)=>x.forEach((z,i)=>t(z===y[i]));
for(let a=5;a<=14;a++)for(let b=-2;b<=2;b++)for(let c=-2;c<=2;c++)for(let d=-2;d<=2;d++){
 const p=q(a,b,c,d), n=L(p);
 for(const z of [q(0,1,0,0),q(0,0,1,0),q(0,0,0,1)]){
  const rz=M(M(p,z),C(p));
  eq(S(A(rz,S(z,-n)),p[0]),cr(p,A(rz,S(z,n))));
 }
}
const qu=[q(1,0,0,0),q(0,1,0,0),q(0,0,1,0),q(0,0,0,1)];
for(let s=0;s<900;s++){
 const bs=Array.from({length:6},(_,j)=>S(qu[(s+j*j+(s>>2)*j)%4],BigInt(1-2*((s>>(j%8))&1))));
 const H=bs.reduce(A,q(0,0,0,0)), n=L(H); if(!n)continue;
 const U=qu[(s>>3)%4], V=M(U,H), bps=bs.map(b=>M(C(H),b));
 eq(bps.reduce(A,q(0,0,0,0)),[n,0n,0n,0n]);
 for(let j=0;j<6;j++){
  const b=bps[j];
  eq(S(im(M(U,bs[j])),n),A(A(S(im(b),V[0]),S(im(V),b[0])),cr(V,b)));
 }
 t(6n*bps.reduce((z,b)=>z+L(im(b)),0n)<= n*(36n-n));
}
console.log(chk+" exact quaternion midpoint/conditional-staple checks");
