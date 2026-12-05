// Exact rational scalar tests for the actual normal-overlap spectral filter.
const ok=(x,m)=>{if(!x)throw Error(m);};
function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a||1n;}
function q(a,b=1){a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b;}ok(b!==0n,"denominator");const g=gcd(a,b);return [a/g,b/g];}
const plus=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),times=(a,b)=>q(a[0]*b[0],a[1]*b[1]),
      inv=a=>q(a[1],a[0]),pow=(a,n)=>q(a[0]**BigInt(n),a[1]**BigInt(n)),
      eq=(a,b)=>a[0]===b[0]&&a[1]===b[1],le=(a,b)=>a[0]*b[1]<=b[0]*a[1];
let count=0;
for(const a of [0,1,2,3,9,20,100])for(const tau2 of [q(1),q(1,4),q(1,16)])for(const p of [1,2,3,7,20,49]){
 const lambda2=q(1,1+a*a),S=q(a,1+a*a),B=times(tau2,inv(plus(lambda2,tau2)));
 let C=q(0),c=times(S,inv(plus(lambda2,tau2)));
 for(let j=0;j<p;j++){C=plus(C,c);c=times(c,B);}
 const R=times(times(S,inv(lambda2)),pow(B,p));
 ok(eq(plus(C,R),q(a)),"true C+R odd inverse split");
 ok(le(times(C,C),times(q(p),inv(tau2))),"sqrt p/tau bound");
 ok(le(times(B,plus(lambda2,tau2)),tau2),"actual resolvent multiplier");
 count++;
}
for(const p of [1,2,16,99]){
 const zero=q(0), B0=q(1);
 ok(eq(times(zero,pow(B0,p)),zero),"zero mode has no odd inverse clip");
}
console.log("exact spectral-power split and clip multiplier tests",count);
