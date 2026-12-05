// Exact two-mass shell-contrast algebra and abstract anchored obstruction.
const ok=(x,m)=>{if(!x)throw Error(m);};
function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a||1n;}
function q(a,b=1){a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b;}ok(b!==0n,"denominator");const g=gcd(a,b);return [a/g,b/g];}
const plus=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),times=(a,b)=>q(a[0]*b[0],a[1]*b[1]),
      sub=(a,b)=>plus(a,q(-b[0],b[1])),inv=a=>q(a[1],a[0]),div=(a,b)=>times(a,inv(b)),
      pow=(a,n)=>q(a[0]**BigInt(n),a[1]**BigInt(n)),le=(a,b)=>a[0]*b[1]<=b[0]*a[1],eq=(a,b)=>le(a,b)&&le(b,a);
const one=q(1),half=q(1,2),zero=q(0);
function den(m,u){const m2=times(m,m);return plus(m2,times(sub(one,m2),u));}
function F(m,u){return div(times(times(m,sub(one,m)),sub(one,u)),den(m,u));}
function B(m,u){
 const mm=times(half,m),c=div(times(half,sub(one,m)),sub(one,mm));
 const B0=div(sub(F(m,u),times(c,F(mm,u))),m);
 const B1=div(times(times(times(sub(one,m),q(3,4)),u),sub(one,u)),times(den(m,u),den(mm,u)));
 ok(eq(B0,B1),"two-mass closed expression");
 ok(le(zero,B0),"nonnegative multiplier");
 return B0;
}
let count=0;
for(const k of [2,3,5,8,10,17,31])for(const u of [zero,q(1,1000),q(1,100),q(1,16),q(1,4),q(3,4),one]){
 const m=q(1,k),p=k*k,X=B(m,u);
 if(eq(u,zero)||eq(u,one))ok(eq(X,zero),"kernel and highest slot cancel");
 else{
   const cut=sub(one,pow(inv(plus(one,u)),p)),C=div(times(sub(one,u),times(cut,cut)),u);
   ok(le(times(q(1,4),X),C)&&le(C,times(q(32,3),X)),"exact clip comparison");
 }
 count++;
}
for(const a of [2,4,10,32]){
 const u=q(1,1+a*a),w=q(1,2),B0=B(q(1,a),u);
 const pW=plus(pow(plus(w,u),2),times(u,sub(one,u)));
 ok(le(pow(w,2),pW),"raw anchored Pfaffian stays bounded below");
 ok(le(q(a*a,100),B0),"local rooted contrast can grow like m^-2");
}
console.log("exact two-mass clip comparisons and kernel cancellations",count,"plus four abstract anchor fixtures");
