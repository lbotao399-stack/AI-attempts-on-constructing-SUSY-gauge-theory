// Exact overlap-plane checks for physical odd two-mass identity and dyadic telescope.
const ok=(b,m)=>{if(!b)throw Error(m)};
function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a||1n;}
function q(a,b=1){a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b;}ok(b!==0n,"denominator");const g=gcd(a,b);return [a/g,b/g];}
const plus=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),times=(a,b)=>q(a[0]*b[0],a[1]*b[1]),
      sub=(a,b)=>plus(a,q(-b[0],b[1])),div=(a,b)=>q(a[0]*b[1],a[1]*b[0]),
      le=(a,b)=>a[0]*b[1]<=b[0]*a[1],eq=(a,b)=>le(a,b)&&le(b,a);
const one=q(1),zero=q(0),sq=x=>times(x,x);
const d=(m,u)=>plus(sq(m),times(sub(one,sq(m)),u));
const F=(m,u)=>div(times(times(m,sub(one,m)),sub(one,u)),d(m,u));
const A=(m,u)=>div(times(sq(m),sub(one,u)),d(m,u));
let slots=0,steps=0;
for(const a of [0,1,2,9,80,null])for(const m0 of [q(1,2),q(1,7),q(1,100)])for(const theta of [q(1,2),q(1,3),q(2,3)]){
  const u=a===null?zero:q(1,1+a*a), s=a===null?zero:q(a,1+a*a); // A=σ² and positive odd plane coefficient S
  let m=m0,total=zero;
  for(let j=0;j<7;j++){
   const next=times(theta,m),c=div(times(theta,sub(one,m)),sub(one,next));
   const B=div(sub(F(m,u),times(c,F(next,u))),m);
   const physical=times(times(sub(one,m),sub(one,sq(theta))),times(div(s,d(m,u)),div(s,d(next,u))));
   ok(eq(physical,B)&&le(zero,B),"exact physical odd two-probe product");
   const grade=times(div(sq(m),sub(one,m)),B);
   ok(eq(grade,sub(A(m,u),A(next,u))),"exact nonnegative dyadic increment");
   total=plus(total,grade);m=next;steps++;
  }
  ok(eq(total,sub(A(m0,u),A(m,u))),"native finite dyadic telescope");
  if(a===null)ok(eq(total,zero),"exact zero mode cancels all local shell marks");
  slots++;
}
console.log("exact physical odd source identities, dyadic tapers and kernel controls",slots,steps);
