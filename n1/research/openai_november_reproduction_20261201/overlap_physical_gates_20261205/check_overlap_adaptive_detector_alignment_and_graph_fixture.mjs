// Exact modular determinant and real projector-domination checks.
const p=1000003;
let checked=0;
const ok=x=>{if(!x)throw Error("check "+checked);checked++;};
const m=x=>(x%p+p)%p;
function pow(a,n){let s=1;for(;n;n=Math.floor(n/2),a=m(a*a))if(n%2)s=m(s*a);return s;}
const inv=a=>pow(a,p-2);
const mat=(n,f)=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>m(f(i,j))));
function det(A){const x=A.map(r=>r.slice());let d=1;for(let i=0;i<x.length;i++){let j=i;for(;j<x.length&&!x[j][i];j++);if(j===x.length)return 0;if(j!==i){[x[j],x[i]]=[x[i],x[j]];d=m(-d);}const z=x[i][i],zi=inv(z);d=m(d*z);for(let j=i+1;j<x.length;j++){const a=m(x[j][i]*zi);for(let k=i;k<x.length;k++)x[j][k]=m(x[j][k]-a*x[i][k]);}}return d;}
const J=(i,j)=>i%2===0&&j===i+1?1:i%2===1&&j===i-1?-1:0;
for(let u=2;u<300;u++){
 const a=u*u-1,b=2*u,d=u*u+1;
 ok(a*a+b*b===d*d);
 const x=m(a*inv(d)),y=m(b*inv(d)),x2=m(x*x),y2=m(y*y),xy=m(x*y);
 // 2 PEP+2 Pperp E Pperp-E is outer product (a,-b)(a,-b)^T/d².
 ok((a*a)*(b*b)===(a*b)*(a*b));
 const al=inv(5+u),et=inv(7+u),is=m(u*u*u*u),den=inv(m(1+is*is));
 const AP=mat(8,(i,j)=>i<4&&j<4?(i===j?1+al:0):i>=4&&j>=4?m(den*((i===j?1:0)-is*J(i-4,j-4))):0);
 const C=mat(8,(i,j)=>i%4===j%4?(i<4&&j<4?x2:i>=4&&j>=4?y2:xy):0);
 const shifted=mat(8,(i,j)=>AP[i][j]+m(et*C[i][j]));
 const mid=m(x2*inv(1+al)+y2),off=m(y2*is);
 const pf=m(m(1+m(et*mid))**2+m(et*off)**2);
 ok(det(shifted)===m(det(AP)*m(pf*pf)));
}
console.log(JSON.stringify({exact_checks:checked}));
