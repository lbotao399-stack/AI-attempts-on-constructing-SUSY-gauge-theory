const z=(r=0n,i=0n)=>[r,i], add=(a,b)=>z(a[0]+b[0],a[1]+b[1]),mul=(a,b)=>z(a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]),neg=a=>z(-a[0],-a[1]);
function det(A){if(!A.length)return z(1n);return A[0].reduce((d,v,j)=>{let x=mul(v,det(A.slice(1).map(r=>r.filter((_,k)=>j!==k))));return add(d,j%2?neg(x):x)},z());}
let n=0;
for(let k=-5n;k<=5n;k++)for(let l=-5n;l<=5n;l++)for(let h=-5n;h<=5n;h++)for(let s=1n;s<=5n;s++)for(let q=1n;q<=5n;q++){
const K=[[0n,k,0n,l],[k,0n,h,0n],[0n,h,0n,0n],[l,0n,0n,0n]],G=K.map((r,i)=>r.map((v,j)=>z(i===j?1n:0n,v)));
const A=G.map((r,i)=>r.map((v,j)=>add(z(i===j?q:0n),j<2?mul(z(s),v):z())));
const base=det(A);let ds=z();
for(let j=0;j<4;j++) ds=add(ds,det(A.map((r,i)=>r.map((v,k)=>k===j?mul(z(q),G[i][k]):v))));
const M=(q+s)**2n+s*s*k*k, rhs=4n*M+s*(2n*((q-s)*k*k-(q+s))+(q+s)*(l*l+h*h));
if(ds[0]*M!==base[0]*rhs||base[1]!==0n||ds[1]!==0n)throw Error("terminal susceptibility identity");
n++;
}
console.log(n);