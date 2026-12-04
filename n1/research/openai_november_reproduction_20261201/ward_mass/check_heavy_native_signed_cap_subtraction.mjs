// Exact rational envelope, local N36 prefactors, and character moments.
const f=(a,b=1)=>[BigInt(a),BigInt(b)];
const add=([a,b],[c,d])=>[a*d+c*b,b*d],mul=([a,b],[c,d])=>[a*c,b*d],cmp=([a,b],[c,d])=>a*d-b*c;
const div=([a,b],[c,d])=>[a*d,b*c], sq=x=>mul(x,x), cube=x=>mul(x,sq(x));
const assert=(b,m)=>{if(!b)throw Error(m)};
const rho=f(1,55),beta=f(15);
assert(cmp(mul(beta,sq(rho)),f(1,2))<0n,'monotonic');
const Aprac=mul(mul(f(2,9),cube(rho)),add(f(1),f(1,36**4)));
assert(cmp(mul(f(2),Aprac),f(268,100000000))<0n,'bound 2A');
let count=0;
for(let i=1;i<=36;i++)for(let d=1;d<=128;d++){
 const r=f(i,720),q=div(sq(mul(r,f(d))),f(6)), A=f(7,29);
 const point=cmp(q,f(1))>0n?div(A,q):A;
 const G=div(f(1),add(f(1),q));
 assert(cmp(point,mul(mul(f(2),A),G))<=0n,'scaled Green envelope');
 // exact sum of squared SU(2) torus weights.
 let total=0n;
 for(let j=0;j<d;j++)total+=BigInt(d-1-2*j)**2n;
 assert(3n*total===BigInt(d)*(BigInt(d)**2n-1n),'character second moment');
 count+=2;
}
console.log(count+' exact comparison and character checks plus two N36 constants');
