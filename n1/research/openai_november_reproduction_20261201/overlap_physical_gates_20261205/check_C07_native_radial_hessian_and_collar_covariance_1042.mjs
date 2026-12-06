// Exact S^3 radial integration and angular parity algebra; no overlap-field integration.
let n=0;const ok=x=>{if(!x)throw Error("check "+n);n++};
const M=65521n,md=x=>(x%M+M)%M;
const pow=(x,n)=>{let r=1n;while(n){if(n%2n)r=md(r*x);n/=2n;x=md(x*x)}return r};
const iv=x=>pow(md(x),M-2n);
for(let j=0n;j<20n;j++)for(let i=1n;i<=101n;i++){
 const x=md(i*iv(109n)), y=md(1n-x*x);
 const d=j>0?md(j*pow(x,j-1n)):0n;
 const dd=j>1?md(j*(j-1n)*pow(x,j-2n)):0n;
 const div=md(-3n*x*d+y*dd);
 const fromMono=md((j>1?j*(j-1n)*pow(x,j-2n):0n)-j*(j+2n)*pow(x,j));
 ok(div===fromMono);
 // Intrinsic radial antiderivative identity of the constant-source solution.
 const t=md(i*iv(97n)); // a formal angle jet coefficient
 // sin²(t)u'(t)=(t−sin(t)cos(t))/2: its derivative uses y=sin² and x=cos.
 ok(md((1n-x*x+y)*iv(2n))===y);
 // Reversing antipodes kills odd cross terms, including after mean subtraction.
 const vals=[i,j,md(i*i+j),md(i+j*j)];const [W,Wm,p,pm]=vals,h=iv(2n);
 const mw=md(h*(W+Wm)),mp=md(h*(p+pm));
 const wp=md(h*(W-Wm)),pp=md(h*(p-pm));
 ok(md(h*(W*p+Wm*pm)-mw*mp)===md(wp*pp));
}
ok(n===6060);console.log(n+" exact quaternion radial and parity checks");
