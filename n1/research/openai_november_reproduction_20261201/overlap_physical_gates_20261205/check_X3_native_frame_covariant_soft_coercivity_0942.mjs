// Exact integer replay of the local color forms in X3_NATIVE_FRAME_COVARIANT_SOFT_COERCIVITY_0942.md.
let seed=1,checks=0; const rnd=()=>{seed=(Math.imul(1664525,seed)+1013904223)>>>0;return BigInt(seed%31-15)};
const v=()=>[rnd(),rnd(),rnd()], dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0n);
const cross=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];
const eq=(a,b)=>{if(a!==b)throw new Error(String(checks));++checks;};
for(let k=0;k<2048;++k) {
 const A=[v(),v(),v()], x=v(), y=v();
 for(const d of [2,3]){
  const a=A.slice(0,d);
  eq(a.reduce((s,u)=>s+dot(cross(u,x),cross(u,y)),0n), a.reduce((s,u)=>s+dot(u,u)*dot(x,y)-dot(u,x)*dot(u,y),0n));
 }
 const [u,w,z]=A, c=cross(u,w);
 eq(dot(c,c),dot(u,u)*dot(w,w)-dot(u,w)**2n);
 const G=A.map(a=>A.map(b=>dot(a,b)));
 const det=G[0][0]*(G[1][1]*G[2][2]-G[1][2]**2n)-G[0][1]*(G[0][1]*G[2][2]-G[0][2]*G[1][2])+G[0][2]*(G[0][1]*G[1][2]-G[0][2]*G[1][1]);
 eq(det,dot(c,z)**2n);
}
console.log(checks+" exact local algebra checks; no measure or propagator claims.");