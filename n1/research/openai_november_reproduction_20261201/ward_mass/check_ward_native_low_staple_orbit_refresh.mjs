// node check_ward_native_low_staple.mjs
let count=0;const ck=x=>{if(!x)throw Error('exact check '+count);++count};
const V=[];
for(let i=0;i<4;i++)for(const s of [-2n,2n]){let q=[0n,0n,0n,0n];q[i]=s;V.push(q)}
for(let j=0;j<16;j++)V.push(Array.from({length:4},(_,i)=>((j>>i)&1)?1n:-1n));
const dot=(q,r)=>q.reduce((s,t,i)=>s+t*r[i],0n), O=([a,b,c,d])=>[b,-a,-d,c];
const K=(q,r,[a,b,c])=>{const x=dot(q,r);return 4n*a+4n*b*x+3n*c*(x*x-4n)};
const mul=(a,b)=>a.map((x,i)=>x*b[i]);
const A=[13n,2n,1n], B=[11n,2n,1n], C=[9n,1n,1n];
for(const q of V)for(const r of V){
 ck(dot(O(q),O(r))===dot(q,r));
 const z=V.reduce((s,x)=>s+K(q,x,A)*K(x,r,B),0n);
 ck(z===96n*K(q,r,mul(A,B)));
 const zo=V.reduce((s,x)=>s+K(q,x,A)*K(x,O(r),B),0n);
 ck(zo===96n*K(q,O(r),mul(A,B)));
 ck(V.reduce((s,x)=>s+K(q,x,A)*K(x,O(q),mul(B,C)),0n)===96n*K(q,O(q),mul(A,mul(B,C))));
 const r2=V.reduce((s,x)=>s+K(q,x,A)*V.reduce((t,y)=>t+K(x,y,B)*K(y,O(q),C),0n),0n);
 ck(r2===96n**2n*K(q,O(q),mul(A,mul(B,C))));
}
for(let a=1n;a<=25n;a++)for(let b=1n;b<=25n;b++){
 // t=a/b=e^H, cosh(H)=(a²+b²)/(2ab). Two equal incoming fluxes
 // output q: (a²+b²)/(2ab) * a²/(a²+b²) = a/(2b), twice.
 ck(2n*(a*a+b*b)*a*a*b===a*(2n*a*b)*(a*a+b*b));
 ck(2n*(a*a+b*b)*b*b*a===b*(2n*a*b)*(a*a+b*b));
 const max=a>b?a:b,min=a>b?b:a;
 ck((max*max+min*min)*min<=2n*max**3n); // e^-2|H| <= sech(H)
}
console.log(count+' exact low-staple orbit and convolution checks');
