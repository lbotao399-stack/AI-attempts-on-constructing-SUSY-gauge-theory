// Exact rational Quaternion-Hurwitz covariance and dual-top ordering.
const Q=[...Array.from({length:8},(_,i)=>Array.from({length:4},(_,j)=>j===i%4?(i<4?2n:-2n):0n)),
 ...Array.from({length:16},(_,i)=>Array.from({length:4},(_,j)=>(i>>j)&1?1n:-1n))];
const mul=(a,b)=>[
a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3],
a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2],
a[0]*b[2]-a[1]*b[3]+a[2]*b[0]+a[3]*b[1],
a[0]*b[3]+a[1]*b[2]-a[2]*b[1]+a[3]*b[0]];
const conj=a=>[a[0],-a[1],-a[2],-a[3]], v=a=>a.slice(1),
 adj=(a,x)=>v(mul(mul(a,[0n,...x]),conj(a))),scale=(x,s)=>x.map(u=>u*s),
 cross=(x,y)=>[x[1]*y[2]-x[2]*y[1],x[2]*y[0]-x[0]*y[2],x[0]*y[1]-x[1]*y[0]],
 prod=(x,y)=>x.reduce((z,a,i)=>z+a*y[i],0n);
let count=0; const ck=x=>{if(!x)throw Error("check "+count);count++},eq=(x,y)=>ck(x.every((s,i)=>s===y[i]));
const e=[[1n,0n,0n],[0n,1n,0n],[0n,0n,1n]];
for(const g of Q){
 const es=e.map(x=>adj(g,x));
 ck(prod(es[0],cross(es[1],es[2]))===64n);
 for(const h of Q)for(const k of Q){
 const h1=adj(g,v(h)),k1=adj(g,v(k));
 eq(cross(h1,k1),scale(adj(g,cross(v(h),v(k))),4n));
 // An edge t' = g t h^{-1} transports a source transforming at h.
 for(const x of e){
   const gp=mul(mul(g,k),conj(h));
   eq(adj(gp,adj(h,x)),scale(adj(g,adj(k,x)),16n));
 }
 }
}
// For an ordered full exterior top, left contraction is (-1)^(number of preceding live slots).
// Source convention order: apply i first, j second. Every slice has even dimension.
const dual=(dim,i,j)=>((i+j-1)%2?-1:1);
for(let d1=2;d1<=20;d1+=2)for(let d2=2;d2<=20;d2+=2)for(let di=0;di<=10;di+=2)
for(let i=0;i<d1;i++)for(let j=0;j<d2;j++){
 let actual=(-1)**i*(-1)**(d1+di+j-1), slice=(-1)**i*(-1)**j;
 ck(actual===-slice);ck(dual(d1+d2+di,i,d1+di+j)===actual);
}
console.log(count+" exact covariance, edge transport, orientation and exterior ordering checks");
