// Self-contained exact BigInt rational replay. No claimed cap numerical integral.
const abs=a=>a<0n?-a:a;
function gcd(a,b){a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b];}return a;}
function q(a,b=1n){a=BigInt(a);b=BigInt(b);if(!b)throw Error("zero denominator");if(b<0n){a=-a;b=-b;}const d=gcd(a,b);return [a/d,b/d];}
const add=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>q(-a[0],a[1]),sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]),inv=a=>q(a[1],a[0]),div=(a,b)=>mul(a,inv(b)),sq=a=>mul(a,a);
const z0=q(0),o=q(1),two=q(2),half=q(1,2);
function pow(a,n){let t=o;for(let i=0;i<n;i++)t=mul(t,a);return t;}
let checks=0;function eq(a,b,label){checks++;if(a[0]!==b[0]||a[1]!==b[1])throw Error(label+": "+a+" != "+b);}
const cosh=x=>mul(half,add(x,inv(x))),sinh=x=>mul(half,sub(x,inv(x)));
for(let N=6;N<=72;N+=6){
 for(const x of [q(1),q(1,2),q(2,3),q(3,4),q(5,7),q(9,10),q(11,12)]){
  for(const B of x[0]===x[1]?[o]:[o,x,inv(x),cosh(x),q(10,11)]){
   const w=mul(two,mul(B,cosh(x)));
   const C2=sub(w,add(sq(B),o));
   if(C2[0]<0n)continue;
   const P=Array.from({length:N+1},(_,i)=>pow(x,i));
   const A=r=>{const u=((r%N)+N)%N;const t=Math.floor(r/N);const a=x[0]===x[1]?q(N-2*u,4):div(sub(P[u],P[N-u]),mul(mul(B,sub(inv(x),x)),add(o,P[N])));return t%2?neg(a):a;};
   const F=r=>sub(mul(B,A(r)),A(r+1));
   for(let r=0;r<N;r++){
    eq(sub(mul(w,A(r)),mul(B,add(A(r-1),A(r+1)))),r===0?o:z0,"literal AP equation");
    eq(A(r+N),neg(A(r)),"AP seam");
    if(r>0){
      eq(sub(F(N-r),F(r)),mul(two,mul(sub(cosh(x),B),A(r))),"physical clock difference");
      eq(add(F(N-r),F(r)),sub(A(r-1),A(r+1)),"physical clock sum");
    }
    if(C2[0]===0n)eq(F(r),div(pow(B,N-r-1),add(o,pow(B,N))),"one-way AP orientation");
   }
   eq(F(N/2),div(P[N/2],mul(B,add(o,P[N]))),"both-arc midpoint");
  }
 }
}
for(let den=4;den<=32;den++){
 let t=q(1,den);const d=add(o,sq(t)),ct=div(sub(o,sq(t)),d),st=div(mul(two,t),d),a=sub(o,ct);
 eq(add(sq(ct),sq(st)),o,"rational circle");
 for(const v of [q(3,4),q(7,8),o,q(9,8),q(5,4)]){
  const B=add(o,mul(v,a)), C=mul(v,st);
  const num=sub(add(o,sq(C)),sq(B));
  eq(num,mul(two,mul(v,mul(a,sub(sub(v,o),mul(v,a))))),"balanced numerator");
  if(v[0]===v[1])eq(num,neg(mul(two,sq(a))),"isotropic fourth-order cancellation");
 }
}
for(let d=2;d<24;d++)for(let k=1;k<18;k++){
 const x=q(d,1),y=q(k+11,12);
 const f0=inv(mul(two,cosh(y))),fp=inv(mul(two,cosh(div(x,y)))),fm=inv(mul(two,cosh(mul(x,y))));
 const S=mul(mul(f0,half),add(inv(fp),inv(fm))), O=mul(mul(f0,half),sub(inv(fm),inv(fp)));
 eq(S,cosh(x),"eliminate holonomy algebraically");
 eq(O,mul(sinh(x),div(sinh(y),cosh(y))),"keep odd holonomy");
}
console.log(checks+" exact AP, midpoint, isotropic balance and reciprocal-ratio assertions passed");
