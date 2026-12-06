// Exact rational coefficient and inequality replay. No fitted or simulated gauge measure.
const gcd=(a,b)=>{a=a<0n?-a:a;while(b){let t=a%b;a=b;b=t}return a||1n};
const R=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b}const g=gcd(a,b);return[a/g,b/g]};
const add=(a,b)=>R(a[0]*b[1]+b[0]*a[1],a[1]*b[1]), sub=(a,b)=>add(a,[-b[0],b[1]]);
const mul=(a,b)=>R(a[0]*b[0],a[1]*b[1]), inv=a=>R(a[1],a[0]), pow=(a,k)=>R(a[0]**BigInt(k),a[1]**BigInt(k));
const le=(a,b)=>a[0]*b[1]<=b[0]*a[1], eq=(a,b)=>le(a,b)&&le(b,a), S=(...x)=>x.reduce(add,R(0));
let n=0;const ck=x=>{if(!x)throw Error("check "+n);n++};
for(let i=1;i<=18;i++)for(let j=1;j<=12;j++)for(let k=2;k<=7;k++)for(let h=0;h<=7;h++){
 const a=R(i,1+j), x=R(j,3+i), y=mul(a,R(h,7)), l=S(a,y), u=S(l,x);
 const q=mul(x,inv(u)), q0=mul(x,inv(S(a,x)));
 const trunc=S(...Array.from({length:k},(_,m)=>mul(pow(x,m),inv(pow(u,m+1)))));
 const response=mul(inv(l),pow(q,k)), at0=mul(inv(a),pow(q0,k));
 ck(eq(sub(inv(l),trunc),response));
 ck(le(mul(at0,R(1,2n**BigInt(k+1))),response)&&le(response,at0));
 if(le(a,x)){ck(le(inv(a),mul(at0,R(2n**BigInt(k)))));}
 else ck(le(at0,mul(pow(x,k),inv(pow(a,k+1)))));
}
// A normalized TWO-SLOT determinant-squared finite secant upper bound does not follow
// from a SINGLE square-root uplift. Verify the sharp doublet derivative-to-secant
// ratio for t/lambda = m^2-1: sqrt(1+t/lambda)=m.
for(let m=2;m<1000;m++){
 const t=R(1), lambda=R(1,BigInt(m*m-1));
 const d=mul(R(1,2),inv(lambda)), sec=R(m-1);
 ck(eq(d,mul(sec,R(m+1,2))));
}
console.log(n+" exact checks");


let count=0;const ck=b=>{if(!b)throw Error(count);count++};
// Let a,b be positive squares to verify the comparability inequality exactly.
for(let i=1n;i<=24n;i++)for(let j=1n;j<=24n;j++)for(let k=1n;k<=8n;k++){
const a=i*i,b=j*j, ab=i*j, t=k;
ck((1n+t*a)*(1n+t*b)>=(1n+t*ab)**2n);
const M=i>j?i:j, m=i<j?i:j;
ck(ab*(M*M+m*m)===M*m*(a+b));
}
// Exact relative-form eigenvalue comparisons on matching diagonal H/_Gamma strata.
for(let p=1n;p<=16n;p++)for(let n=p;n<=20n;n++)for(let d=1n;d<=20n;d++){
 const E=n-p; const admissible=E*d<=(d-1n)*p&&E*d<=(d-1n)*n;
 if(admissible){ck(n*d>=p&&n*d<=p*(2n*d-1n));ck(p*d>=n&&p*d<=n*(2n*d-1n));}
}
console.log(count+" exact finite-comparison checks");
