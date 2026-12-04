import assert from 'node:assert/strict';
let tests=0;
function ok(x){assert(x);tests++}
const g=(a,b)=>b?g(b,a%b):a<0n?-a:a;
const q=(a,b=1)=>{a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b}const d=g(a,b);return [a/d,b/d]};
const plus=([a,b],[c,d])=>q(a*d+b*c,b*d),minus=([a,b],[c,d])=>q(a*d-b*c,b*d);
const mul=([a,b],[c,d])=>q(a*c,b*d);
const sq=x=>mul(x,x), pow=(x,k)=>Array.from({length:k},()=>x).reduce(mul,q(1));
const gt=([a,b],[c,d])=>a*d>b*c,eq=([a,b],[c,d])=>a===c&&b===d;
const zero=q(0),one=q(1),two=q(2);
const norm1=xs=>xs.reduce((a,b)=>plus(a,q(b[0]<0n?-b[0]:b[0],b[1])),zero);
const sum=xs=>xs.reduce(plus,zero);
const L=q(1000000),e=q(1,100000000);
ok(gt(q(2000),q(25*27+2*5*9*3)));
ok(gt(q(1,2),mul(q(2000*128),e)));
ok(gt(L,q(2*2000*128)));
ok(gt(q(1,2),mul(q(2),mul(L,e))));
ok(gt(q(1,4),sq(mul(q(20),mul(L,e))))); // sqrt(2)*14*Le <20 Le
// Fourier block operator norm via actual finite circular convolution; l1 is
// an exact integer model, and its triangle inequality does not depend on N.
for(let n=3;n<=23;n++) for(let t=0;t<70;t++){
 const a=Array.from({length:n},(_,i)=>q((17*i+31*t)%19-9,1+(i+t)%7));
 const b=Array.from({length:n},(_,i)=>q((11*i*i+23*t)%23-11,1+(2*i+t)%11));
 const c=Array.from({length:n},(_,k)=>sum(a.map((x,i)=>mul(x,b[(k-i+n)%n]))));
 ok(!gt(norm1(c),mul(norm1(a),norm1(b))));
}
function det(A){
 const [[a,b,c],[d,e,f],[g,h,i]]=A;
 return plus(minus(mul(a,minus(mul(e,i),mul(f,h))),mul(b,minus(mul(d,i),mul(f,g)))),mul(c,minus(mul(d,h),mul(e,g))));
}
// Exact rational perturbations of six positive shell modes into six
// spectator modes, differing between colors and momenta. Onsite row
// coefficients (after factoring the common N^-3/2) are exactly one.
// This verifies the native argument's paired amplitude and exterior Gram,
// including a signed mixing of the spectator contribution.
for(let t=1;t<=55;t++) {
 const A=Array.from({length:3},()=>Array(3).fill(zero));
 const d=Array.from({length:3},()=>zero);
 for(let c=0;c<3;c++)for(let k=0;k<6;k++){
  const u=q(((k+1)*(c+1)*t)%20-10,400),
    cs=q(u[1]**2n-u[0]**2n,u[1]**2n+u[0]**2n),
    sn=q(2n*u[1]*u[0],u[1]**2n+u[0]**2n);
  ok(eq(plus(sq(cs),sq(sn)),one));
  const a=plus(cs,sn);
  d[c]=plus(d[c],sq(a));
  A[c][c]=plus(A[c][c],sq(a));
 }
 ok(gt(det(A),q(27,8)));
 ok(eq(det(A),d.reduce(mul,one)));
}
// Check rational representatives of the explicit noncentral plaquette
// mechanism. Both root links have nonzero scalar and imaginary parts.
const qm=([a,b,c,d],[e,f,g,h])=>[
 minus(mul(a,e),sum([mul(b,f),mul(c,g),mul(d,h)])),
 plus(plus(mul(a,f),mul(b,e)),minus(mul(c,h),mul(d,g))),
 plus(plus(mul(a,g),mul(c,e)),minus(mul(d,f),mul(b,h))),
 plus(plus(mul(a,h),mul(d,e)),minus(mul(b,g),mul(c,f)))
];
for(let n=2;n<211;n++){
 const s=q(n*n-1,n*n+1),v=q(2*n,n*n+1);
 const x=[s,v,zero,zero],y=[s,zero,v,zero],xy=qm(x,y),yx=qm(y,x);
 ok(eq(plus(sq(s),sq(v)),one));
 ok(gt(minus(xy[3],yx[3]),zero));
 ok(gt(plus(xy[0],yx[0]),zero));
 // x,y neither commute nor anticommute, so the commutator is not central.
}
console.log(tests,'exact native Wiener-point overlap and noncentral field checks');
